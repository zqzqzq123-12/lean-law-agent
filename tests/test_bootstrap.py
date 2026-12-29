"""Check bootstrap publication, rollback and recovery on private databases."""
from argparse import Namespace
from contextlib import closing
import json
import os
from pathlib import Path
import shutil
import sqlite3
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
with patch.object(sys, "path", [str(ROOT / "tools"), *sys.path]):
    import build_db as bootstrap


class BootstrapTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.seed = Path(tmp.name).resolve() / "seed.sqlite3"
        names = {"Residence", "Bonus", "Subject"}
        cls.pairs = [(m, s) for m, s in bootstrap.sources(bootstrap.law.DB) if m.stem in names]
        cls.keys = [json.loads(m.read_text(encoding="utf-8"))["id"] for m, _ in cls.pairs]
        library = bootstrap.law.library()
        if library.is_file():
            # The source is always read-only. Only the private copy is trimmed.
            with closing(sqlite3.connect(library.as_uri() + "?mode=ro", uri=True)) as source:
                with closing(sqlite3.connect(cls.seed)) as db, db:
                    source.backup(db)
                    db.execute("DELETE FROM rules WHERE id NOT IN (?,?,?) OR version <> '1'", cls.keys)
                    if db.execute("SELECT count(*) FROM rules").fetchone()[0] == 3:
                        return
            cls.seed.unlink()
        # On a clean checkout compile only one module per source group, once.
        bootstrap.compile_rules(cls.pairs, cls.seed)

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        self.target = self.work / "private.sqlite3"
        self.index = self.work / "theorems.sqlite3"
        env = patch.dict(os.environ, LEAN_LAW_DB=str(self.target))
        env.start()
        self.addCleanup(env.stop)

    def build(self):
        def cached(pairs, stage):
            shutil.copyfile(self.seed, stage)

        # Exercise the real merge, index, path checks and cleanup.
        with patch.object(bootstrap, "sources", return_value=self.pairs), \
                patch.object(bootstrap, "compile_rules", cached):
            return bootstrap.build()

    def rows(self):
        with closing(sqlite3.connect(self.target.as_uri() + "?mode=ro", uri=True)) as db:
            self.assertEqual(db.execute("PRAGMA integrity_check").fetchall(), [("ok",)])
            return db.execute("SELECT * FROM rules ORDER BY id, version").fetchall()

    def seed_local(self, *, conflict=False):
        """Retain one valid custom record, optionally occupying an incoming key."""
        shutil.copyfile(self.seed, self.target)
        with closing(sqlite3.connect(self.target)) as db, db:
            db.execute("DELETE FROM rules WHERE id <> ?", (self.keys[-1],))
            raw, code = db.execute("SELECT metadata,source FROM rules").fetchone()
            meta = json.loads(raw)
            if not conflict:
                meta["id"] = "cn.local.subject"
            meta["title"] = "本地自建规则"
            raw = json.dumps(meta, ensure_ascii=False, sort_keys=True)
            db.execute("UPDATE rules SET id=?,metadata=?,digest=?,stored_at='2020-01-01'",
                       (meta["id"], raw, bootstrap.law.rule_digest(raw, code)))
        bootstrap.theorems.run(Namespace(command="build"))

    def test_fresh_build_and_repeat(self):
        first = self.build()
        self.assertEqual(first["added"], 3)
        self.assertEqual(first["theorems"], first["axiom_free"])
        before = self.rows()
        again = self.build()
        self.assertEqual(again["added"], 0)
        self.assertEqual(again["content_digest"], first["content_digest"])
        self.assertEqual(self.rows(), before)
        self.assertEqual(bootstrap.theorems.run(Namespace(command="stats"))["modules"], 3)

    def test_custom_record_and_receipt_survive_rebuild(self):
        self.seed_local()
        original, = self.rows()
        self.assertEqual(self.build()["added"], 3)
        self.assertEqual(self.build()["added"], 0)
        self.assertIn(original, self.rows())
        with closing(sqlite3.connect(self.index)) as db:
            keys = {row[0] for row in db.execute("SELECT module_id FROM modules")}
        self.assertEqual(keys, set(self.keys) | {"cn.local.subject"})

    def test_version_conflict_aborts_all_inserts(self):
        self.seed_local(conflict=True)
        before, index = self.rows(), self.index.read_bytes()
        with self.assertRaises(bootstrap.law.Stop) as caught:
            self.build()
        self.assertEqual(caught.exception.data["status"], "VERSION_CONFLICT")
        self.assertEqual(caught.exception.data["id"], self.keys[-1])
        self.assertEqual(self.rows(), before)
        self.assertEqual(self.index.read_bytes(), index)

    def test_source_digest_mismatch_aborts_all_inserts(self):
        self.seed_local()
        with closing(sqlite3.connect(self.target)) as db, db:
            db.execute("UPDATE rules SET source = source || 'changed'")
        before, index = self.rows(), self.index.read_bytes()
        with self.assertRaises(ValueError):
            self.build()
        self.assertEqual(self.rows(), before)
        self.assertEqual(self.index.read_bytes(), index)

    def test_failure_during_merge_rolls_back_earlier_inserts(self):
        self.seed_local()
        # SQLite FAIL leaves earlier rows in the transaction until the caller rolls back.
        with closing(sqlite3.connect(self.target)) as db, db:
            db.execute("""
                CREATE TRIGGER stop_second_insert BEFORE INSERT ON rules
                WHEN (SELECT count(*) FROM rules) = 2
                BEGIN SELECT RAISE(FAIL, 'interrupted insert'); END
            """)
        before, index = self.rows(), self.index.read_bytes()
        with self.assertRaisesRegex(sqlite3.IntegrityError, "interrupted insert"):
            self.build()
        self.assertEqual(self.rows(), before)
        self.assertEqual(self.index.read_bytes(), index)

    def test_source_pairs_are_required_in_each_group(self):
        for meta, source in self.pairs:
            folder = self.work / meta.parent.name
            folder.mkdir()
            for file in (meta, source):
                (folder / file.name).touch()
        self.assertEqual(len(bootstrap.sources(self.work)), 3)
        for meta, source in self.pairs:
            for missing in (meta, source):
                with self.subTest(missing=missing.name):
                    path = self.work / missing.parent.name / missing.name
                    path.unlink()
                    with self.assertRaises(ValueError):
                        bootstrap.sources(self.work)
                    path.touch()

    def test_interrupted_compilation_discards_partial_stage(self):
        def interrupt(meta, source):
            stage = bootstrap.law.library()
            self.assertNotEqual(stage, self.target)
            if stage.exists():
                raise KeyboardInterrupt
            shutil.copyfile(self.seed, stage)
            with closing(sqlite3.connect(stage)) as db, db:
                db.execute("DELETE FROM rules WHERE id <> ?", (self.keys[0],))
            return {"status": "STORED"}

        for existing in (False, True):
            with self.subTest(existing=existing):
                if existing:
                    self.seed_local()
                    before, index = self.rows(), self.index.read_bytes()
                with patch.object(bootstrap, "sources", return_value=self.pairs), \
                        patch.object(bootstrap.law, "store_rule", interrupt), \
                        self.assertRaises(KeyboardInterrupt):
                    bootstrap.build()
                self.assertEqual(bootstrap.law.library(), self.target)
                self.assertFalse(list(self.work.glob(".compile-*")))
                if existing:
                    self.assertEqual(self.rows(), before)
                    self.assertEqual(self.index.read_bytes(), index)
                else:
                    self.assertFalse(self.target.exists())
                    self.assertFalse(self.index.exists())

    def test_index_refresh_interruption_is_detected_and_recoverable(self):
        self.seed_local()
        old = self.index.read_bytes()
        with patch.object(bootstrap.theorems, "run", side_effect=KeyboardInterrupt), \
                self.assertRaises(KeyboardInterrupt):
            self.build()
        self.assertEqual(len(self.rows()), 4)
        self.assertEqual(self.index.read_bytes(), old)
        with self.assertRaises(bootstrap.law.Stop) as caught:
            bootstrap.theorems.run(Namespace(command="stats"))
        self.assertEqual(caught.exception.data["status"], "INDEX_STALE")
        self.assertEqual(self.build()["added"], 0)
        self.assertEqual(bootstrap.theorems.run(Namespace(command="stats"))["modules"], 4)

    def test_index_cannot_alias_library(self):
        with bootstrap.use_database(self.index), self.assertRaises(ValueError):
            self.build()
        self.assertFalse(self.index.exists())
        shutil.copyfile(self.seed, self.target)
        before = self.rows()
        for link in ("hardlink", "symlink"):
            with self.subTest(link=link):
                if link == "hardlink":
                    os.link(self.target, self.index)
                else:
                    self.index.symlink_to(self.target)
                with self.assertRaises(ValueError):
                    self.build()
                self.assertTrue(self.index.samefile(self.target))
                self.assertEqual(self.rows(), before)
                self.index.unlink()

    def test_foreign_index_rejected_before_publication(self):
        for kind in ("directory", "text", "sqlite"):
            with self.subTest(kind=kind):
                folder = self.work / kind
                folder.mkdir()
                index = folder / "theorems.sqlite3"
                target = folder / "private.sqlite3"
                if kind == "directory":
                    index.mkdir()
                elif kind == "text":
                    index.write_bytes(b"unrelated file")
                else:
                    with closing(sqlite3.connect(index)) as db, db:
                        db.execute("CREATE TABLE unrelated (id INTEGER PRIMARY KEY)")
                before = index.read_bytes() if index.is_file() else None
                with bootstrap.use_database(target), \
                        self.assertRaises(bootstrap.law.Stop) as caught:
                    self.build()
                self.assertEqual(caught.exception.data["status"], "INVALID_INDEX_PATH")
                if before is None:
                    self.assertTrue(index.is_dir())
                else:
                    self.assertEqual(index.read_bytes(), before)
                self.assertFalse(target.exists())


if __name__ == "__main__":
    unittest.main()
