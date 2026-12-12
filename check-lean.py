"""Build the local EST-Q lemma checks outside the source tree.

Requires a prebuilt Mathlib. Supply the root of a Lake packages directory
containing mathlib, or run this program under "lake env" with LEAN_PATH set.
No downloads or updates are performed by this script.
"""
from pathlib import Path
import argparse
import os
import re
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent / "QGap"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def order_modules():
    left = {p.stem: p for p in BASE.glob("QGap*.lean")}
    while left:
        for name, path in sorted(left.items()):
            text = path.read_text()
            imports = re.findall(r"^import (QGap\w+)", text, re.M)
            if any(key in left for key in imports):
                continue
            if re.search(r"\b(sorry|admit|native_decide|sorryAx|unsafe)\b|^\s*(?:private\s+)?axiom\s", text, re.M):
                raise ValueError("Unexpected proof placeholder or trust override in "+path.name)
            yield name, text.count("#print axioms ")
            del left[name]
            break
        else:
            raise ValueError("Circular imports")


def verify():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--toolchain", help="An already installed elan toolchain")
    opt = parser.parse_args()
    cmd = ["lean"] + (["+" + opt.toolchain] if opt.toolchain else [])
    env = dict(os.environ)
    if opt.packages:
        path = opt.packages.expanduser().resolve()
        pkgs = ["mathlib", "batteries", "Qq", "aesop", "proofwidgets",
                "importGraph", "LeanSearchClient", "plausible", "Cli"]
        paths = [str(path / pkg / ".lake/build/lib/lean") for pkg in pkgs]
        if not (Path(paths[0]) / "Mathlib").is_dir():
            raise FileNotFoundError("Mathlib build missing below --packages")
    else:
        paths = [env.get("LEAN_PATH", "")]
        if not paths[0]:
            raise ValueError("Use --packages or provide LEAN_PATH")
    subprocess.run(cmd + ["--version"], check=True, env=env)
    with tempfile.TemporaryDirectory(prefix="qgap-lean-") as dest:
        env["LEAN_PATH"] = os.pathsep.join([dest] + paths)
        for name, expected in order_modules():
            print("Verifying", name, flush=True)
            proc = subprocess.run(cmd + ["-j2", "-o", str(Path(dest) / (name+".olean")),
                                        name+".lean"], env=env, cwd=BASE, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(proc.stdout.strip(), flush=True)
            proc.check_returncode()
            found = re.findall(r"depends on axioms:\s*\[([^]]*)\]", proc.stdout)
            plain = proc.stdout.count("does not depend on any axioms")
            if not expected or len(found) + plain < expected or "warning:" in proc.stdout:
                raise RuntimeError("Missing axiom report or unexpected warning: " + name)
            for report in found:
                extra = {w.strip() for w in report.split(",")} - AXIOMS
                if extra:
                    raise RuntimeError("Unexpected axioms: " + str(extra))
    print("Local EST-Q lemmas checked. This does not certify the entire paper.")


if __name__ == "__main__":
    verify()
