#!/usr/bin/env python3
"""Check source pairs in isolation, then publish only missing rule versions."""

import argparse
from contextlib import closing, contextmanager
import json
import os
from pathlib import Path
import sqlite3
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import lean_law as law
import theorems


@contextmanager
def use_database(path):
    previous = os.environ.get("LEAN_LAW_DB")
    os.environ["LEAN_LAW_DB"] = str(path)
    try:
        yield
    finally:
        if previous is None:
            os.environ.pop("LEAN_LAW_DB", None)
        else:
            os.environ["LEAN_LAW_DB"] = previous


def sources(folder):
    pairs = []
    for group in ("examples", "pit", "individual"):
        base = folder / group
        files = {p.stem for p in base.glob("*.lean")}
        metadata = {p.stem for p in base.glob("*.json")}
        if not metadata or files != metadata:
            raise ValueError(f"{base} 缺少配对的 .lean 或 .json 文件 {sorted(files ^ metadata)}")
        pairs.extend((base / (stem + ".json"), base / (stem + ".lean"))
                     for stem in sorted(files))
    return pairs


def compile_rules(pairs, stage):
    with use_database(stage):
        for meta, src in pairs:
            try:
                info = law.store_rule(meta, src)
            except law.Stop as exc:
                exc.data["source"] = meta.name
                raise
            if info["status"] != "STORED":
                raise ValueError(f"重复的模块编号和版本 {meta}")
        result = theorems.build(stage.with_name("theorems.sqlite3"), *theorems.snapshot())
        if result["theorems"] != result["axiom_free"] or len(pairs) != result["modules"]:
            raise ValueError("规则或证明记录不完整，未写入工作库")


def merge(stage, destination):
    """SQLite serializes competing writers. Preserve all local additions."""
    if not destination.exists():
        try:
            os.link(stage, destination)
        except FileExistsError:
            pass  # Another build has already published a complete database.
        else:
            with closing(sqlite3.connect(destination)) as db:
                return db.execute("SELECT COUNT(*) FROM rules").fetchone()[0]
    with closing(sqlite3.connect(destination, timeout=30)) as db, db:
        db.execute("ATTACH DATABASE ? AS incoming", (str(stage),))
        db.execute("BEGIN IMMEDIATE")
        if db.execute("PRAGMA main.integrity_check").fetchone()[0] != "ok":
            raise ValueError("现有规则库未通过 SQLite 完整性检查")
        for key, version, raw, code, digest in db.execute(
                "SELECT id,version,metadata,source,digest FROM main.rules"):
            data = json.loads(raw, object_pairs_hook=law.unique)
            if (data["id"], data["version"]) != (key, version) or law.rule_digest(raw, code) != digest:
                raise ValueError(f"现有记录与摘要不一致 {key} v{version}")
        conflict = db.execute(
            "SELECT a.id,a.version FROM main.rules a JOIN incoming.rules b "
            "USING(id,version) WHERE a.digest <> b.digest LIMIT 1").fetchone()
        if conflict:
            raise law.Stop("VERSION_CONFLICT", "同一版本内容不同，原库未修改",
                           id=conflict[0], version=conflict[1])
        columns = "id,version,metadata,source,digest,receipt,stored_at"
        return db.execute(
            f"INSERT INTO main.rules ({columns}) SELECT {columns} FROM incoming.rules AS a "
            "WHERE NOT EXISTS (SELECT 1 FROM main.rules b WHERE a.id=b.id AND a.version=b.version)"
        ).rowcount


def build():
    target = law.library()
    index = target.with_name("theorems.sqlite3")
    if target == index or index.is_symlink() or (index.exists() and target.exists() and index.samefile(target)):
        raise ValueError("工作库与派生索引必须使用不同的文件")
    theorems.check_index_target(index)
    target.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".compile-", dir=target.parent) as temp:
        stage = Path(temp) / "local.sqlite3"
        compile_rules(sources(law.DB), stage)
        added = merge(stage, target)
    # The index fingerprint detects interrupted refreshes.
    result = theorems.run(argparse.Namespace(command="build"))
    return dict(added=added, **result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    try:
        print(json.dumps(build(), ensure_ascii=False, indent=2))
    except law.Stop as exc:
        sys.exit(json.dumps(exc.data, ensure_ascii=False))
    except (OSError, ValueError, KeyError, TypeError, sqlite3.Error) as exc:
        sys.exit(f"建库失败，请核对源文件、目录和现有数据库。{exc}")
