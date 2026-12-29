"""Exercise archive checks on fresh, isolated packets with and without proofs."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
sys.path.insert(0, str(ROOT / "scripts"))
import tax_case as tc
import tax_evidence as ev


class PacketIntegrity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.source = ROOT / "examples/cn-pit"
        cls.original = Path(tmp.name) / "original"
        tc.publish(cls.source, cls.original, do_pdf=False, quiet=True)

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.packet = shutil.copytree(self.original, self.work / "packet")
        self.manifest = self.packet / "manifest.json"

    def refresh(self, name):
        # Isolate content checks from ordinary file digest mismatches.
        data = tc.read(self.manifest)
        data["files"][name] = ev.digest(self.packet / name)
        tc.write_json(self.manifest, data)

    def rejected(self, cmd):
        run = subprocess.run([sys.executable, "-B", ROOT / "scripts/tax_case.py",
                              cmd, self.packet], text=True, capture_output=True, timeout=60)
        self.assertEqual(run.returncode, 2, run.stderr + run.stdout)
        self.assertNotIn("Traceback", run.stderr)
        self.assertFalse(run.stdout)
        return run.stderr

    def test_required_proof_files(self):
        for name in ("Claim.lean", "Case.lean", "trace.json", "lean.log"):
            with self.subTest(name=name):
                data = tc.read(self.original / "manifest.json")
                del data["files"][name]
                tc.write_json(self.manifest, data)
                with self.assertRaisesRegex(ValueError, name):
                    ev.check_packet(self.packet)
        self.assertIn("lean.log", self.rejected("trace"))
        (self.packet / "lean.log").unlink()
        self.assertIn("lean.log", self.rejected("audit"))

    def test_blank_file_and_false_lean_receipt(self):
        for name in ("Case.lean", "lean.log", "answer.md", "mapping.md"):
            with self.subTest(name=name):
                (self.packet / name).write_bytes(b"  \n")
                self.refresh(name)
                with self.assertRaisesRegex(ValueError, name):
                    ev.check_packet(self.packet)
                shutil.copyfile(self.original / name, self.packet / name)
                self.refresh(name)
        log = self.packet / "lean.log"
        log.write_text(log.read_text().replace("'caseAnnual'", "'caseWrong'"))
        self.refresh(log.name)
        self.assertIn("caseAnnual", self.rejected("audit"))

    def test_changed_result_after_refresh(self):
        for field, value in (("status", "NEED_FACTS"), ("mode", "incomplete"),
                             ("legal_review", "APPROVED"), ("case_sha256", "0" * 64),
                             ("theorems", []), ("rules", {})):
            with self.subTest(field=field):
                result = tc.read(self.original / "result.json")
                result[field] = value
                tc.write_json(self.packet / "result.json", result)
                self.refresh("result.json")
                with self.assertRaises(ValueError):
                    ev.check_packet(self.packet)

    def test_format_and_missing_manifest(self):
        for version in ("CN-TAX 1.3", "CN-TAX 9.0", None):
            with self.subTest(version=version):
                data = tc.read(self.original / "manifest.json")
                data["format"] = version
                del data["files"]["trace.json"]
                tc.write_json(self.manifest, data)
                with self.assertRaises(ValueError):
                    ev.check_packet(self.packet)
        (self.packet / "trace.json").unlink()
        tc.write_json(self.manifest, dict(data, format="CN-TAX 1.3"))
        self.assertIn("版本", self.rejected("trace"))
        self.manifest.unlink()
        result = tc.read(self.packet / "result.json")
        del result["format"]
        tc.write_json(self.packet / "result.json", result)
        self.assertIn("清单", self.rejected("audit"))

    def test_invalid_json_fails_cleanly(self):
        for payload in ('[]', '{"files":null}', '{"files":{},"files":{}}', '{'):
            with self.subTest(payload=payload):
                self.manifest.write_text(payload)
                with self.assertRaises(ValueError):
                    ev.check_packet(self.packet)
        self.assertIn("manifest.json", self.rejected("audit"))
        shutil.copyfile(self.original / "manifest.json", self.manifest)
        for name in ("draft.json", "brief.json", "input.json", "result.json",
                     "evidence.json", "trace.json"):
            with self.subTest(name=name):
                (self.packet / name).write_text('[]')
                self.refresh(name)
                with self.assertRaises(ValueError):
                    ev.check_packet(self.packet)
                shutil.copyfile(self.original / name, self.packet / name)
                self.refresh(name)
        (self.packet / "result.json").write_text('{"status":"VERIFIED","rules":NaN}')
        self.refresh("result.json")
        self.assertIn("result.json", self.rejected("trace"))

    def test_links_never_open_targets(self):
        original_open = Path.open

        def guarded(path, *args, **kwargs):
            if path.is_symlink() or path.parent.is_symlink():
                self.fail("archive check opened a linked path")
            return original_open(path, *args, **kwargs)

        for name in ("manifest.json", "Claim.lean", "reviewed"):
            with self.subTest(name=name):
                link = self.packet / name
                if link.is_file():
                    link.unlink()
                target = self.original if name == "reviewed" else self.original / name
                link.symlink_to(target, target_is_directory=target.is_dir())
                with patch.object(Path, "open", guarded), self.assertRaisesRegex(ValueError, "符号链接"):
                    ev.check_packet(self.packet)
                link.unlink()
                if target.is_file():
                    shutil.copyfile(target, link)

    def test_previous_formats_and_optional_files(self):
        self.assertTrue(ev.check_packet(self.packet))
        (self.packet / "notes.txt").write_text("notes")
        self.assertTrue(ev.check_packet(self.packet))
        (self.packet / "reviewed").mkdir()
        module = self.packet / "reviewed/cn.pit.family-1.lean"
        shutil.copyfile(ROOT / "rules/pit/Family.lean", module)
        with self.assertRaisesRegex(ValueError, module.name):
            ev.check_packet(self.packet)
        self.refresh("reviewed/" + module.name)
        self.assertTrue(ev.check_packet(self.packet))
        (self.packet / "report.pdf").write_bytes(b"%PDF")
        with self.assertRaisesRegex(ValueError, "report.pdf"):
            ev.check_packet(self.packet)
        src = shutil.copytree(self.source, self.work / "src")
        for fmt in ("CN-TAX 1.3", "CN-TAX 1.2"):
            legacy = fmt == "CN-TAX 1.2"
            if legacy:
                d = tc.read(src / "brief.json")
                d["citations"] = [[r["title"], r["url"], r["rule"]] for r in d["citations"]]
                tc.write_json(src / "brief.json", d)
            dest = self.work / fmt
            tc.publish(src, dest, do_pdf=False, quiet=True, legacy=legacy, replay_format=fmt)
            self.assertTrue(ev.check_packet(dest))
            self.assertFalse((dest / "trace.json").exists())

    def test_incomplete_packet_cannot_claim_verification(self):
        src = self.work / "src"
        src.mkdir()
        d = tc.read(self.source / "brief.json")
        for citation in d["citations"]:
            citation.pop("claims", None)
        d.update(mode="incomplete", rules={}, bindings={}, money={}, ledger=[],
                 decision="尚需调取预缴记录。", proof_scope="未作个案证明。", synopsis="材料不齐。",
                 refs={"reason1": [2, 3], "reason2": [1], "action": [4]})
        tc.write_json(src / "brief.json", d)
        self.packet = self.work / "incomplete"
        self.manifest = self.packet / "manifest.json"
        tc.publish(src, self.packet, do_pdf=False, quiet=True)
        self.assertTrue(ev.check_packet(self.packet))
        result = tc.read(self.packet / "result.json")
        self.assertEqual(result["status"], "NEED_FACTS")
        tc.write_json(self.packet / "result.json", dict(result, status="VERIFIED"))
        self.refresh("result.json")
        self.assertIn("材料不足", self.rejected("audit"))


if __name__ == "__main__":
    unittest.main()
