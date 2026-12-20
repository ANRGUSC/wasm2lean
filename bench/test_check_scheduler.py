"""Ready scheduling honors actual dependencies and fails closed."""
from threading import Event
import unittest

from wasm2lean.check import generated_dependencies, schedule_ready


class CheckScheduler(unittest.TestCase):
    def run_graph(self, deps, run, jobs=2, keep_going=False, alive=lambda: True):
        return schedule_ready(deps, run, bool, jobs, keep_going=keep_going,
                              weight=dict.fromkeys(deps, 1), alive=alive)

    def test_releases_a_child_without_waiting_for_unrelated_file(self):
        child_finished = Event()

        def run(path):
            if path == 'long':
                return child_finished.wait(timeout=3)
            if path == 'short-child':
                child_finished.set()
            return True

        done, pending = self.run_graph({'long': set(), 'short': set(), 'short-child': {'short'},
                                        'root': {'long', 'short-child'}}, run)
        self.assertEqual(pending, set())
        self.assertTrue(all(done.values()))

    def test_failed_dependency_does_not_run_its_users(self):
        deps = {'bad': set(), 'child': {'bad'}, 'other': set(), 'root': {'child', 'other'}}
        done, pending = self.run_graph(deps, lambda path: path != 'bad', jobs=1, keep_going=True)
        self.assertEqual(done, {'bad': False, 'other': True})
        self.assertEqual(pending, {'child', 'root'})
        done, pending = self.run_graph(deps, lambda path: path != 'bad', jobs=1)
        self.assertEqual(done, {'bad': False})
        self.assertEqual(pending, {'child', 'other', 'root'})

    def test_deadline_does_not_start_more_work(self):
        self.assertEqual(self.run_graph({'file': set()}, lambda _: True, alive=lambda: False),
                         ({}, {'file'}))

    def test_generated_imports_are_resolved_before_execution(self):
        files = {'Foo/Def.lean': 'import Wasm2Lean\nset_option Elab.async false\n',
                 'Foo.lean': 'import Wasm2Lean\nimport Foo.Def\nset_option Elab.async false\n'}
        valid = [['Foo/Def.lean'], ['Foo.lean']]
        self.assertEqual(generated_dependencies(files, valid),
                         {'Foo/Def.lean': set(), 'Foo.lean': {'Foo/Def.lean'}})
        for invalid in (valid[::-1], [['Foo.lean', 'Foo/Def.lean']], [valid[0]], valid + valid):
            with self.assertRaises(ValueError):
                generated_dependencies(files, invalid)


if __name__ == '__main__':
    unittest.main()
