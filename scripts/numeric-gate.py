"""Numerical check gate; separate executable checks from Lean proof obligations."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

REQUIRED = {
    "check-bridge-certificates.py", "check-clock-barrier.py",
    "check-peak-components.py", "check-direct-source-bands.py",
    "check-screened-double.py",
    "check-cycle-normal-form.py", "check-paired-classes.py", "rounding_chains.py",
}


def run(folder, required=REQUIRED, timeout=90):
    names = required | {p.name for p in folder.glob("check-*.py")}
    files = [folder / name for name in sorted(names)]
    missing = {p.name for p in files if not p.is_file()}
    if missing:
        print("Missing required checks:", sorted(missing), file=sys.stderr)
        return 2
    failed = []
    for script in files:
        try:
            args = ["--self-test"] if script.name == "check-peak-components.py" else []
            result = subprocess.run(
                [sys.executable, "-B", "-X", "utf8", str(script), *args],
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
        for name in sorted(REQUIRED):
            (root / name).write_text("pass", encoding="utf8")
        for name in sorted(REQUIRED):
            path = root / name
            path.unlink()
            if run(root) != 2:
                return 1
            path.write_text("pass", encoding="utf8")
        (root / "check-peak-components.py").write_text(
            "import sys\nassert sys.argv[1:] == ['--self-test']\n", encoding="utf8"
        )
        if run(root) != 0:
            return 1
        (root / "check-added.py").write_text("raise SystemExit(1)", encoding="utf8")
        if run(root) != 1:
            return 1
        # Isolate the timeout: slow interpreter startup on unrelated checks must not count.
        slow = root / "timeout"
        slow.mkdir()
        (slow / "check-slow.py").write_text("import time; time.sleep(1)", encoding="utf8")
        if run(slow, required=set(), timeout=0.05) != 1:
            return 1
    print("PASS: missing requirements, success, discovered failure and timeout")
    return 0


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    if sys.argv[1:]:
        sys.exit("usage: python scripts/numeric-gate.py [--selftest]")
    sys.exit(run(Path(__file__).resolve().parent))
