"""The scoped exporter must retain every audited theorem and its dependencies."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import MagicMock, patch, call

from bench import nanoda, runner_swap


class ReplayRunnerCapacity(unittest.TestCase):
    def test_swap_plan_reserves_disk_and_accounts_for_existing_swap(self):
        gib = runner_swap.GIB
        # Observed hosted runner: ~80 GiB free disk and 3 GiB existing swap.
        self.assertEqual(runner_swap.additional_swap(80 * gib, 3 * gib), 61 * gib)
        self.assertEqual(runner_swap.additional_swap(60 * gib, 0), 52 * gib)
        self.assertEqual(runner_swap.additional_swap(60 * gib, 10 * gib), 52 * gib)
        self.assertEqual(runner_swap.additional_swap(0, 64 * gib), 0)
        self.assertEqual(runner_swap.additional_swap(0, 48 * gib), 0)
        # Swap metadata must not eat into the required minimum.
        self.assertEqual(runner_swap.additional_swap(56 * gib + runner_swap.MIB, 0),
                         48 * gib + runner_swap.MIB)
        with self.assertRaisesRegex(ValueError, "disk headroom"):
            runner_swap.additional_swap(56 * gib, 0)
        with self.assertRaisesRegex(ValueError, "disk headroom"):
            runner_swap.additional_swap(20 * gib, 3 * gib)
        with self.assertRaises(ValueError):
            runner_swap.additional_swap(-1, 0)

    def test_swap_activation_is_checked_and_file_remains_private(self):
        gib = runner_swap.GIB
        before = {"SwapFree": 3 * gib}
        after = {"SwapFree": 64 * gib - runner_swap.MIB}
        with TemporaryDirectory() as tmp, \
                patch.object(runner_swap, "memory_info", side_effect=[before, after]), \
                patch.object(runner_swap.shutil, "disk_usage", return_value=MagicMock(free=80 * gib)), \
                patch.object(runner_swap.subprocess, "run") as run:
            runner_swap.provision(tmp)
            files = list(Path(tmp).iterdir())
            self.assertEqual(len(files), 1)
            name = str(files[0])
            self.assertEqual(files[0].stat().st_mode & 0o777, 0o600)
            self.assertEqual(run.call_args_list, [
                call(["dd", "if=/dev/zero", f"of={name}", "bs=1M",
                      "count=62464", "status=none"], check=True),
                call(["mkswap", name], check=True),
                call(["sudo", "-n", "swapon", name], check=True),
            ])

    def test_failed_activation_does_not_leave_the_swapfile(self):
        gib = runner_swap.GIB
        with TemporaryDirectory() as tmp, \
                patch.object(runner_swap, "memory_info", return_value={"SwapFree": 0}), \
                patch.object(runner_swap.shutil, "disk_usage", return_value=MagicMock(free=80 * gib)), \
                patch.object(runner_swap.subprocess, "run",
                             side_effect=[None, None, subprocess.CalledProcessError(1, "swapon")]):
            with self.assertRaises(subprocess.CalledProcessError):
                runner_swap.provision(tmp)
            self.assertFalse(list(Path(tmp).iterdir()))

    def test_swap_activation_must_produce_actual_headroom(self):
        gib = runner_swap.GIB
        with TemporaryDirectory() as tmp, \
                patch.object(runner_swap, "memory_info", return_value={"SwapFree": 0}), \
                patch.object(runner_swap.shutil, "disk_usage", return_value=MagicMock(free=80 * gib)), \
                patch.object(runner_swap.subprocess, "run"):
            with self.assertRaisesRegex(ValueError, "after provisioning"):
                runner_swap.provision(tmp)


class Scope(unittest.TestCase):
    def test_stack_configuration_keeps_strict_replay(self):
        with TemporaryDirectory() as tmp, patch.object(nanoda, 'GEN', tmp):
            def run(cmd, **opts):
                if cmd[0] == 'lean':
                    self.assertEqual(cmd[-1], 'Bundle=2')
                    opts['stdout'].write(b'fixture export')
                    return subprocess.CompletedProcess(cmd, 0)
                config = json.loads(Path(cmd[1]).read_text())
                self.assertEqual(config['stack_size_bytes'], 4 << 30)
                self.assertEqual(config['num_threads'], 1)
                self.assertTrue(config['unpermitted_axiom_hard_error'])
                self.assertEqual(config['permitted_axioms'], nanoda.AXIOMS)
                return subprocess.CompletedProcess(cmd, -6, stdout=b'worker stack overflow')

            with patch.object(nanoda, 'tool', side_effect=lambda name: name), \
                    patch.object(nanoda.subprocess, 'run', side_effect=run):
                row = nanoda.check('Bundle', 1, tmp, {'Bundle': 2}, stack_mib=4096)
            self.assertFalse(row['ok'])
            self.assertEqual(row['rc'], -6)
            self.assertEqual(row['stack_size_bytes'], 4 << 30)

    def test_prolonged_check_is_not_success_and_reports_actual_exit(self):
        command = ['nanoda_bin', 'config.json']
        child = MagicMock()
        child.__enter__.return_value = child
        child.pid = 123
        child.returncode = -15
        child.communicate.side_effect = [
            subprocess.TimeoutExpired(command, 60),
            subprocess.TimeoutExpired(command, 60),
            (b'killed before completion', None),
        ]
        with patch.object(nanoda, 'tool', return_value='nanoda_bin'), \
                patch.object(nanoda.subprocess, 'Popen', return_value=child), \
                patch('builtins.print') as log:
            checked = nanoda.run_checker('config.json', progress_seconds=60)
        self.assertEqual(child.communicate.call_count, 3)
        self.assertEqual(log.call_count, 2)
        self.assertEqual(checked.returncode, -15)
        self.assertEqual(checked.stdout, b'killed before completion')

    def test_invalid_counts(self):
        self.assertEqual(nanoda.namespace_counts(['A=1', 'B=10']), {'A': 1, 'B': 10})
        for bad in ('A=2', 'B=0', 'A.B=1', 'B=1.0', '=1', 'B=-1', 'B'):
            with self.assertRaises(ValueError):
                nanoda.namespace_counts(['A=1', bad])

    @unittest.skipUnless(os.environ.get('LEAN_BIN'), 'requires pinned Lean tools')
    def test_scoped_closure(self):
        with TemporaryDirectory() as tmp, patch.object(nanoda, 'GEN', tmp):
            # The rejected theorem is not referenced by either accepted proof.
            # Its axiom is outside the replay namespace, so only a transitive
            # check catches the extra assumption.
            (Path(tmp) / 'Bundle.lean').write_text(
                'def Accepted.length : List Nat → Nat\n  | [] => 0\n  | _ :: xs => Accepted.length xs + 1\n'
                'axiom unsupported : False\n'
                'theorem Accepted.first : True := trivial\n'
                'theorem Accepted.second : True := Accepted.first\n'
                'theorem Rejected.other : False := unsupported\n')
            subprocess.run([nanoda.tool('lean'), '-o', 'Bundle.olean', 'Bundle.lean'],
                           cwd=tmp, check=True)
            # Export and check in distinct directories, matching the hosted
            # handoff. Check neither a regenerated proof nor a prior verdict.
            exported = Path(tmp) / 'Bundle.export'
            row = nanoda.export_module('Bundle', exported, {'Accepted': 2})
            self.assertNotIn('error', row)
            self.assertNotIn('ok', row)
            with TemporaryDirectory() as independent:
                serial = nanoda.check_export(exported, row, 1, independent, stack_mib=4096)
                good = nanoda.check_export(exported, row, 2, independent, stack_mib=4096,
                                           progress_seconds=60)
                self.assertTrue(serial['ok'], serial)
                self.assertEqual(good['declarations'], serial['declarations'])
                self.assertEqual(good['threads'], 2)
                self.assertTrue(exported.exists())
                with self.assertRaisesRegex(ValueError, 'changed export size'):
                    nanoda.check_export(exported, dict(row, export_bytes=1), 1, independent)
            self.assertTrue(good['ok'], good)
            self.assertEqual(good['stack_size_bytes'], 4 << 30)
            for count in (1, 3):
                row = nanoda.check('Bundle', 1, tmp, {'Accepted': count})
                self.assertFalse(row['ok'])
                self.assertIn('found 2', row['error'])
            for threads in (1, 2):
                row = nanoda.check('Bundle', threads, tmp, {'Accepted': 2, 'Rejected': 1})
                self.assertFalse(row['ok'])
                self.assertGreater(row['rc'], 0)
                self.assertIn('unsupported', row['output'])


if __name__ == '__main__':
    unittest.main()
