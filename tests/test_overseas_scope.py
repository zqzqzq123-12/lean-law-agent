"""Independent domestic-scope checks against coherent, partial and contradictory files."""
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools
import json
import os
import shutil
import subprocess
import sys
import unittest

ROOT = Path(os.getenv("LEAN_LAW_SKILL", Path(__file__).resolve().parents[1])).resolve()
SRC = ROOT / 'rules/individual/OverseasScope.lean'
META = SRC.with_suffix('.json')
RULE_ID = 'cn.ind.overseas_scope'


def opt(v):
    return 'none' if v is None else 'some ' + str(v).lower()


def rows(data):
    return '[' + ','.join(f'⟨{year},{opt(days)},{opt(gap)}⟩' for year, days, gap in data) + ']'


def facts(year, data=(), source=True, home=False, resident=True, payer=True, filed=True):
    return ('{year := %d, foreignSource := %s, domicile := %s, resident := %s, '
            'foreignPayer := %s, filed := %s, history := %s}') % (
                year, opt(source), opt(home), opt(resident), opt(payer), opt(filed), rows(data))


class OverseasScopeTests(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.cwd = Path(work.name).resolve()
        self.env = dict(os.environ, LEAN_LAW_DB=str(self.cwd / 'rules.sqlite3'), PYTHONDONTWRITEBYTECODE='1')
        for key in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH'):
            self.env.pop(key, None)

    def prove(self, goals, before=''):
        lean = self.env.get('LEAN_LAW_BIN') or shutil.which('lean')
        self.assertTrue(lean)
        src = before + '\n' + SRC.read_text() + '\nopen CN.Individual.OverseasScope\n'
        for n, goal in enumerate(goals):
            src += f'theorem trial{n} : {goal} := by decide\n#print axioms trial{n}\n'
        p = subprocess.run([lean,'--stdin'], cwd=self.cwd, input=src, env=self.env, text=True,
                           capture_output=True, timeout=90)
        self.assertEqual(p.returncode, 0, '\n'.join(x for x in (p.stdout+p.stderr).splitlines()
                                                    if 'does not depend' not in x)[:1000])
        self.assertNotIn('warning:', p.stdout+p.stderr)
        self.assertEqual(p.stdout.count('does not depend on any axioms'), len(goals))

    def test_sparse_years_and_leap_cycles(self):
        goals = []
        for year in (2024, 2025, 2026):
            for count, gap in itertools.product((None, 182, 183, 184), (None, 30, 31)):
                for full in (False, True):
                    record = [(year-1,count,gap)]
                    if full:
                        record += [(y,200,12) for y in range(max(2019,year-6), year-1)]
                    if year == 2024 or gap == 31 or count == 182:
                        answer = 'exempt'
                    elif full and count is not None and gap is not None:
                        answer = 'taxable'
                    else:
                        answer = 'needHistory'
                    goals.append(f'explain {facts(year,record)} = .{answer}')
        for record,ans in [
            ([(2024,366,0)], 'needHistory'), ([(2023,366,0)], 'invalid'),
            ([(2026,200,31)], 'invalid'), ([(2019,100,31)], 'invalid'),
            ([(2023,340,31)], 'invalid'), ([(2023,100,12), (2023,100,12)], 'invalid'),
            ([(2025,None,31),(2024,366,1)], 'invalid')]:
            goals.append(f'explain {facts(2026,record)} = .{ans}')
        self.prove(goals)

    def test_payer_filing_and_status(self):
        goals = []
        for payer, filed in itertools.product((None,False,True), repeat=2):
            for hist, ans in [
                ([(y, 184, 30) for y in range(2020, 2026)], 'taxable'),
                ([], 'taxable' if payer is False else 'needHistory'),
                ([(2021,182,None)], 'taxable' if payer is False else 'needPayer' if payer is None
                 else 'exempt' if filed else 'needFiling')]:
                goals.append(f'explain {facts(2026,hist,payer=payer,filed=filed)} = .{ans}')
        for kwargs, ans in [
            (dict(source=False), 'outside'), (dict(source=None), 'needSource'),
            (dict(resident=None), 'needResident'), (dict(home=True,resident=False), 'invalid'),
            (dict(home=True,resident=None), 'taxable'), (dict(home=None), 'needDomicile'),
            (dict(home=None,payer=False), 'taxable'), (dict(resident=False), 'nonresident')]:
            goals.append(f'explain {facts(2024,**kwargs)} = .{ans}')
        self.prove(goals)

    def test_join_residence_and_official_periods(self):
        # Tax bureau Q&A, 2019 no. 34. One trip in 2025 changes 2026 but not 2025.
        past = [(y, 366 if y in (2020,2024) else 365, 0) for y in range(2019,2025)]
        goals = []
        for y, hist, answer in [(2024,past[:-1],False),(2025,past,True),
                                 (2026,past[1:]+[(2025,None,31)],False)]:
            case = facts(y,hist).replace('resident := some true',
                    f'resident := CN.PIT.residentStatus {y} (some false) (some 183) true')
            goals.append(f'assess {case} = {opt(answer)}')
        for d,closed,ans in [(182,False,None),(182,True,False),(183,False,True)]:
            case = facts(2026,payer=False).replace('resident := some true',
                   f'resident := CN.PIT.residentStatus 2026 (some false) (some {d}) {str(closed).lower()}')
            goals.append(f'assess {case} = {opt(ans)}')
        self.prove(goals, (ROOT/'rules/examples/Residence.lean').read_text())

    def test_store_readback(self):
        def call(*args):
            p = subprocess.run([sys.executable,'-B',ROOT/'scripts/lean_law.py',*args],
                               env=self.env, cwd=self.cwd, text=True, capture_output=True, timeout=90)
            self.assertEqual(p.returncode, 0, p.stdout+p.stderr)
            return json.loads(p.stdout)
        saved = call('store',META,SRC)
        self.assertEqual(saved['status'], 'STORED')
        record = call('show',RULE_ID,'1')
        self.assertEqual(record['source'], SRC.read_text())
        self.assertEqual(record['metadata'], json.loads(META.read_text()))
        self.assertEqual(record['digest'], saved['digest'])
        self.assertEqual(record['legal_review'], 'PENDING')
        self.assertIn(RULE_ID, [r['id'] for r in call('search','此前六年')['candidates']])


if __name__ == '__main__':
    unittest.main()
