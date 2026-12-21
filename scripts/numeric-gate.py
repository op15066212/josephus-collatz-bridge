"""Numerical check gate; separate executable checks from Lean proof obligations."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

REQUIRED = {"check-paired-classes.py"}


def run(folder, required=REQUIRED, timeout=90):
    files = sorted(folder.glob("check-*.py"))
    missing = required - {path.name for path in files}
    if missing:
        print("Missing required checks:", sorted(missing), file=sys.stderr)
        return 2
    failed = []
    for script in files:
        try:
            result = subprocess.run(
                [sys.executable, "-B", "-X", "utf8", str(script)],
                cwd=folder.parent,
                timeout=timeout,
            )
        except (OSError, subprocess.TimeoutExpired) as error:
            print(script.name, error, file=sys.stderr)
            failed.append(script.name)
            continue
        print(script.name, "rc=", result.returncode, flush=True)
        if result.returncode:
            failed.append(script.name)
    print("Numerical checks:", len(files), "failed:", failed)
    return int(bool(failed))


def selftest():
    with TemporaryDirectory() as temporary:
        root = Path(temporary)
        if run(root) != 2:
            return 1
        (root / "check-paired-classes.py").write_text("assert __debug__", encoding="utf8")
        if run(root) != 0:
            return 1
        (root / "check-added.py").write_text('assert False, "intentional control"', encoding="utf8")
        (root / "check-added.py").write_text("raise SystemExit(1)", encoding="utf8")
        if run(root) != 1:
            return 1
        (root / "check-added.py").write_text("pass", encoding="utf8")
        (root / "check-slow.py").write_text("import time; time.sleep(1)", encoding="utf8")
        if run(root, timeout=0.05) != 1:
            return 1
    print("PASS: required, success and discovered failure cases")
    return 0


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    if sys.argv[1:]:
        sys.exit("usage: python scripts/check-numeric-gate.py [--selftest]")
    sys.exit(run(Path(__file__).resolve().parent))
