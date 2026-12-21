"""Run LeanChecker inside 'lake env' so only the checker is stopped on failure."""
import subprocess
import sys


def replay(command):
    # Lean 4.37 schedules every module before checking the first result. Once
    # it reports an error it can still spend hours waiting for the other tasks.
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True) as child:
        try:
            for line in child.stdout:
                print(line, end="", flush=True)
                if line.startswith("leanchecker found a problem in "):
                    # Give Lean time to finish printing the error.
                    try:
                        child.wait(timeout=1)
                    except subprocess.TimeoutExpired:
                        child.kill()
                    print(child.stdout.read(), end="", flush=True)
                    return 1
            return child.wait()
        finally:
            if child.poll() is None:
                child.kill()


if __name__ == "__main__":
    library, = sys.argv[1:]
    sys.exit(replay(["leanchecker", library]))
