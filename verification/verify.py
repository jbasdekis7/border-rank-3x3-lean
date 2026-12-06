"""Replay the exact border-rank proof and audit it in a separate Lean process."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
SLUG = "aist-border-rank-3x3-matrix-multiplication"
TARGET = "S_aist_border_rank_3x3_matrix_multiplication"
FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
STRICT = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
AXIOM_REPORT = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"


def checked_file(path, size, digest):
    data = path.read_bytes()
    if len(data) != size or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected size or SHA-256 for {path.name}")
    return data


def check_sources():
    proof = checked_file(ROOT / "proof" / f"{SLUG}.lean", 200342,
                         "aa7c12ceab3d5161182bb024a223bc92162e214ade56c364d91a496aa5b9d4c8")
    statement = checked_file(ROOT / "proof/statements" / f"{SLUG}.lean", 3213,
                             "81e3a355daa7e8c995c674025c711d30f3feb6cd3259e43a0137fcd2a49d9850")
    modules = ROOT / "proof/modules"
    order = (modules / "order.txt").read_text(encoding="utf-8").splitlines()
    if len(order) != 46 or set(order) != {p.stem for p in modules.glob("*.lean")}:
        raise ValueError("Module inventory differs from the release")
    # The submission adds one attribution header and places each module body in a section.
    header = proof.decode("utf-8").split("\n\nsection\n\n", 1)[0]
    blocks = [header]
    available = {"Mathlib", "OMAStatements." + TARGET}
    for name in order:
        lines = (modules / f"{name}.lean").read_text(encoding="utf-8-sig").splitlines()
        i = 0
        while i < len(lines) and (not lines[i].strip() or lines[i].startswith("import ")):
            if lines[i].strip():
                dep = lines[i].split()[1]
                if dep not in available and not dep.startswith("Mathlib."):
                    raise ValueError(f"{name} imports {dep} before it is available")
            i += 1
        body = "\n".join(lines[i:]).strip("\n")
        blocks.append("section\n\n" + body + "\n\nend")
        available.add(name)
    if ("\n\n".join(blocks) + "\n").encode() != proof:
        raise ValueError("The modular sources do not reproduce the submitted proof")
    print("Verified both digests and reproduced all 200,342 proof bytes from 46 module bodies.", flush=True)
    return proof, statement


def environment(checkout):
    for repo, rev in [(checkout, FC_REV), (checkout / ".lake/packages/mathlib", MATHLIB_REV)]:
        actual = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
        if actual != rev:
            raise ValueError(f"{repo.name} must be at {rev}")
    # Lake selects the right executable, package search paths and native library paths.
    query = ("import json,os,shutil; print(json.dumps([shutil.which('lean'),"
             "{k:os.environ[k] for k in ('LEAN_PATH','PATH','LEAN_SYSROOT','LD_LIBRARY_PATH',"
             "'DYLD_LIBRARY_PATH') if k in os.environ}]))")
    raw = subprocess.check_output(["lake", "env", sys.executable, "-c", query], cwd=checkout)
    exe, settings = json.loads(raw)
    if not exe:
        raise ValueError("Lake could not locate the Lean executable")
    binary = str((checkout / exe).resolve())
    for key in ("LEAN_PATH", "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
        if key in settings:
            settings[key] = os.pathsep.join(str((checkout / p).resolve())
                                            for p in settings[key].split(os.pathsep) if p)
    env = {**os.environ, **settings}
    version = subprocess.check_output([binary, "--version"], env=env, text=True).strip()
    if "version 4.33.1," not in version or LEAN_REV not in version:
        raise ValueError(f"Unexpected compiler: {version}")
    print(version, flush=True)
    return binary, env


def lean(binary, env, scratch, module, flags, emit_object):
    args = [binary, *flags]
    if emit_object:
        args += ["-o", module + ".olean"]
    print(f"Checking {module}", flush=True)
    started = time.monotonic()
    result = subprocess.run([*args, module + ".lean"], cwd=scratch, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout.decode("utf-8", errors="replace")
    sys.stdout.buffer.write(result.stdout)
    sys.stdout.flush()
    result.check_returncode()
    print(f"Passed in {time.monotonic() - started:.3f} s", flush=True)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--formal-conjectures", type=Path, help="prepared checkout at the README pin")
    group.add_argument("--sources-only", action="store_true", help="compare archive bytes without invoking Lean")
    args = parser.parse_args()
    proof, statement = check_sources()
    if args.sources_only:
        return
    binary, env = environment(args.formal_conjectures.resolve())
    with tempfile.TemporaryDirectory(prefix="border-rank-3x3-") as tmp:
        scratch = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([tmp, env["LEAN_PATH"]])
        (scratch / "OMAStatements").mkdir()
        (scratch / "OMAStatements" / (TARGET + ".lean")).write_bytes(statement)
        (scratch / "ExactRoot.lean").write_bytes(proof)
        shutil.copyfile(ROOT / "verification/RootAudit.lean", scratch / "RootAudit.lean")
        # The verbatim catalogue question contains its own placeholder.
        lean(binary, env, scratch, "OMAStatements/" + TARGET, STRICT[:2], True)
        lean(binary, env, scratch, "ExactRoot", STRICT, True)
        output = lean(binary, env, scratch, "RootAudit", STRICT, False)
        reports = [line.strip() for line in output.splitlines() if "depends on axioms" in line]
        if reports != [AXIOM_REPORT]:
            raise ValueError(f"Unexpected axiom audit: {reports}")
    print("Exact upstream type and all three standard axioms verified.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Verification failed: {exc}")
