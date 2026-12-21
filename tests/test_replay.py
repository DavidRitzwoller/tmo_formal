"""Exercise the replay wrapper without compiling the library."""
from contextlib import redirect_stdout
import io
import sys
import unittest

from scripts.replay import replay


class ReplayTests(unittest.TestCase):
    def run_checker(self, source):
        output = io.StringIO()
        with redirect_stdout(output):
            code = replay([sys.executable, "-c", source])
        return code, output.getvalue()

    def test_success_and_ordinary_failure(self):
        self.assertEqual(self.run_checker("print('done')"), (0, "done\n"))
        self.assertEqual(self.run_checker("raise SystemExit(7)"), (7, ""))

    def test_diagnostic_always_fails_and_keeps_details(self):
        message = "leanchecker found a problem in Test.Module"
        self.assertEqual(self.run_checker(f"print({message!r}); print('details')"),
                         (1, message + "\ndetails\n"))

    def test_failed_replay_stops_before_the_remaining_work(self):
        code, output = self.run_checker(
            "import sys, time\n"
            "print('leanchecker found a problem in Test.Module', file=sys.stderr)\n"
            "time.sleep(5)\n"
            "print('remaining work')"
        )
        self.assertEqual(code, 1)
        self.assertEqual(output, "leanchecker found a problem in Test.Module\n")
