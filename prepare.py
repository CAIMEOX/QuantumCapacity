#!/usr/bin/env python3
"""Reuse a matching mathlib cache and materialize pinned Lean sources locally."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
LAKE = ROOT / ".lake"
# local library, archive label, GitHub repository, revision, sha256, module prefix
PINS = [
    ("mipstar", "MIPStarRE", "LionSR/MIPStarRE",
     "5fc363bc8b77b1a6bbdaaeea634f1b0f3ff0ad79",
     "9a63f16ca736f36fa74d037c2f368c9374a8722dca71e2d56ab2961d7f2f081b", "MIPStarRE"),
    ("mipre", "MIPRE", "vidick/MIPRE-formalization",
     "5926bdff5db621f44682a101007ef2fe3ae8d970",
     "89acfbcb3b53001f54ae09d2e7dd5798a4c51390e70cbf7901347592bd8bf3c2", "MIPRE"),
    ("qit", "Lean-QIT", "QuAIR/Lean-QIT",
     "8a931d4bda61ba503cfc0728704cfef5dedf2cff",
     "1be4f1097724dc591cdbdee99fd28e4e759541dc7b5d6491d3678d7bc03f7945", "QIT"),
    ("quantum", "lean-quantum", "Hayata-Yamasaki-Group/lean-quantum",
     "a1256b75b8df99c8b2112a771f5a470d5e06648e",
     "0d2050be9921682404300753676a4e469d286b67f0cbd8302277cdc648cc2cc2", "Quantum"),
]


# Extract just the import closures, not unrelated examples or theorem stubs.
# These revisions use one import per line. A missing dependency fails the build.
TARGETS = {
    "mipstar": ["MIPStarRE.LDT.Test.MainTheorem.MainFormal"],
    "mipre": ["MIPRE.TailoredMIP"],
    "qit": ["QIT.Coding.Quantum.Basic", "QIT.Core.Map.ChoiCharacterization",
            "QIT.Channels.Stinespring", "QIT.Information.Entropy.StrongSubadditivity",
            "QIT.Information.AlickiFannesWinter", "QIT.Information.Entropy.MaximallyMixed",
            "QIT.Asymptotic.Typicality", "QIT.OneShot.GentleMeasurement"],
    "quantum": ["Quantum.QuantumEntropy.VonNeumann.Basic"],
}


def retain_imports(tree, module, roots):
    pending = roots.copy()
    keep = set()
    pattern = re.compile(r"^(?:(?:public|meta|private|all) )*import +(?:all +)?("
                         + re.escape(module) + r"(?:\.[\w']+)+)", re.M)
    while pending:
        p = tree / (pending.pop().replace(".", "/") + ".lean")
        if p in keep:
            continue
        keep.add(p)
        pending.extend(pattern.findall(p.read_text()))
    for p in (tree / module).rglob("*.lean"):
        if p not in keep:
            p.unlink()


def check_cache(cache):
    """Check all revisions before installing any symlinks. Never replace a package."""
    cache = cache.resolve(strict=True)
    if (cache / "mathlib/lean-toolchain").read_text().strip() != (ROOT / "lean-toolchain").read_text().strip():
        raise SystemExit("mathlib toolchain mismatch")
    packages = LAKE / "packages"
    packages.mkdir(parents=True, exist_ok=True)
    pairs = []
    for dep in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
        src, dest = cache / dep["name"], packages / dep["name"]
        for args, want in [(["rev-parse", "HEAD"], dep["rev"]),
                           (["remote", "get-url", "origin"], dep["url"])]:
            got = subprocess.check_output(["git", "-C", str(src), *args], text=True).strip()
            if got != want:
                raise SystemExit(f"{src}: expected {want}, got {got}")
        if dest.exists() or dest.is_symlink():
            if dest.resolve() != src.resolve():
                raise SystemExit(f"refusing to replace {dest}")
        else:
            pairs.append((src, dest))
    for src, dest in pairs:
        dest.symlink_to(src, target_is_directory=True)
    print(f"mathlib cache verified: {cache}")


def materialize(pin, offline):
    name, label, repo, rev, digest, module = pin
    archive = LAKE / "upstream" / f"{label}-{rev[:7]}.tar.gz"
    archive.parent.mkdir(parents=True, exist_ok=True)
    if not archive.exists():
        if offline:
            raise SystemExit(f"missing archive {archive}")
        with tempfile.TemporaryDirectory(dir=archive.parent) as tmp:
            data = Path(tmp) / "archive"
            subprocess.run(["curl", "-fsSL", "--retry", "3", "-o", str(data),
                            f"https://codeload.github.com/{repo}/tar.gz/{rev}"], check=True)
            if hashlib.sha256(data.read_bytes()).hexdigest() != digest:
                raise SystemExit(f"checksum mismatch for {repo}")
            data.rename(archive)
    if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"checksum mismatch for {archive}")
    patch = ROOT / "patches" / f"{name}.patch"
    key = digest + (hashlib.sha256(patch.read_bytes()).hexdigest() if patch.exists() else "")
    key += hashlib.sha256(json.dumps(TARGETS[name]).encode()).hexdigest()
    dst = LAKE / "vendor" / name
    stamp = dst / ".pin"
    if stamp.exists() and stamp.read_text() == key and (dst / module).is_dir():
        print(f"{repo} @ {rev[:12]} ready")
        return
    dst.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dst.parent) as tmp:
        tree = Path(tmp) / "src"
        tree.mkdir()
        with tarfile.open(archive) as tar:
            for entry in tar:
                if not entry.isfile():
                    continue
                parts = Path(entry.name).parts
                if len(parts) < 2 or ".." in parts or parts[0] != repo.split("/")[1] + "-" + rev:
                    raise SystemExit(f"bad archive path: {entry.name}")
                rel = Path(*parts[1:])
                if str(rel) != "LICENSE" and not (parts[1] == module and rel.suffix == ".lean"):
                    continue
                path = tree / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(tar.extractfile(entry).read())
        if not (tree / module).is_dir():
            raise SystemExit(f"{repo} missing {module}")
        if patch.exists():
            # Do not let git discover a parent repository and skip nested paths.
            env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(tree.parent))
            subprocess.run(["git", "apply", "--whitespace=nowarn", str(patch)],
                           cwd=tree, env=env, check=True)
        retain_imports(tree, module, TARGETS[name])
        (tree / ".pin").write_text(key)
        if dst.exists():
            if not stamp.exists() or dst.is_symlink():
                raise SystemExit(f"refusing to replace {dst}")
            dst.rename(Path(tmp) / "old")
        tree.rename(dst)
    print(f"{repo} @ {rev[:12]} prepared")


def sync_checks():
    """Keep the Lake roots and the QGap imports in sync without changing proofs."""
    cfg = ROOT / "lakefile.toml"
    old = updated = cfg.read_text()
    groups = {}
    for library, pattern in (("QGap", r"QGap[A-Za-z0-9_]*"),
                             ("Operational", r"(?:QC|QGapOperational)[A-Za-z0-9_]*")):
        modules = sorted(p.stem for p in (ROOT / library).glob("*.lean"))
        if not modules or not all(re.fullmatch(pattern, m) for m in modules):
            raise SystemExit(f"no proofs or invalid module name in {library}")
        groups[library] = modules
        section = f'name = "{library}"\nsrcDir = "{library}"\nallowNonModules = true\n'
        prefix, sep, rest = updated.partition(section)
        if not sep or not rest.startswith("roots = [\n") or "\n]" not in rest:
            raise SystemExit(f"could not locate {library} roots")
        roots = "roots = [\n" + "".join(f'  "{m}",\n' for m in modules) + "]"
        updated = prefix + sep + roots + rest.split("\n]", 1)[1]
        print(f"{library}: {len(modules)} modules")
    if old != updated:
        cfg.write_text(updated)
    checks = ROOT / "QuantumCapacity/Checks.lean"
    imports = "".join(f"import {m}\n" for m in groups["QGap"])
    if not checks.exists() or checks.read_text() != imports:
        checks.write_text(imports)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="path to .lake/packages")
    parser.add_argument("--no-link", action="store_true", help="use project-local Lake packages")
    parser.add_argument("--offline", action="store_true", help="do not retrieve missing archives")
    parser.add_argument("--sync-checks", action="store_true", help="synchronize QGap and Operational modules")
    args = parser.parse_args()
    if args.cache is not None and not args.no_link:
        check_cache(args.cache.expanduser())
    for pin in PINS:
        materialize(pin, args.offline)
    if args.sync_checks:
        sync_checks()
