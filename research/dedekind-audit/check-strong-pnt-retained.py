#!/usr/bin/env python3
"""Run with `lake env python3 research/strong-pnt/check.py` at the repository root."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from contextlib import nullcontext
import os
import re
import subprocess
import tarfile
import urllib.request

PINS = {
    "Architect": (
        "YaelDillies/lean-architect",
        "b471dd8ff6d67365584217c059b8cd138b555ab6",
        "14c4a66f31c7d76d63a257dc7ac4d810577ed65a912561f1261fc58d9b7b341a",
    ),
    "PrimeNumberTheoremAnd": (
        "AlexKontorovich/PrimeNumberTheoremAnd",
        "471f10c8164d59ed782680c5cd5d884e632e43c9",
        "ce2702ba429cb70e096674eb1150cf58e740098ff2a849b6e840df395bbc9742",
    ),
}

parser = ArgumentParser(description=__doc__)
parser.add_argument("--archives", type=Path, help="Directory containing predownloaded pinned tarballs")
args = parser.parse_args()

root = Path.cwd().resolve()
if Path.cwd() != root or "LEAN_PATH" not in os.environ:
    raise SystemExit("Run through lake env from the repository root, after the Lake build.")

with nullcontext(Path(__file__).resolve().parent / "strong-pnt") as tmp:
    workspace = Path(tmp)
    workspace.mkdir(parents=True, exist_ok=True)
    out = workspace / "lib"
    sources = {}
    for prefix, (repo, commit, checksum) in PINS.items():
        archive = workspace / (prefix + ".tar.gz")
        url = f"https://codeload.github.com/{repo}/tar.gz/{commit}"
        if args.archives is None:
            with urllib.request.urlopen(url, timeout=90) as response:
                archive.write_bytes(response.read())
        else:
            archive = args.archives / archive.name
        if sha256(archive.read_bytes()).hexdigest() != checksum:
            raise SystemExit(f"Unexpected archive checksum: {prefix}")
        with tarfile.open(archive) as tar:
            source_dir = Path(tar.getnames()[0].rstrip("/")).name
            tar.extractall(workspace, filter="data")
        sources[prefix] = workspace / source_dir

    lean_path = [str((root / p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *lean_path]))
    built = set()

    def build(module):
        prefix = module.split(".")[0]
        if prefix not in sources or module in built:
            return
        src = sources[prefix]
        path = Path(module.replace(".", "/") + ".lean")
        imports = re.findall(r"^\s*(?:public |private )?import(?: all)? ([\w.]+)",
                             (src / path).read_text(), re.M)
        for dep in imports:
            build(dep)
        dest = out / path.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        opts = []
        if prefix == "PrimeNumberTheoremAnd":
            # Match the elaboration options of the upstream Lake package.
            opts = ["-Dpp.unicode.fun=true", "-Dpp.proofs.withType=false",
                    "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=false"]
        print(f"Checking {module}", flush=True)
        subprocess.run(["lean", *opts, "-o", str(dest), str(path)],
                       cwd=src, env=env, check=True)
        built.add(module)

    for name in ("PrimeAbel", "PerronRamp", "PrimeBandReduction"):
        src = root / "research" / "strong-pnt"
        out.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", str(out / (name + ".olean")),
                        name + ".lean"], cwd=src, env=env, check=True)

    build("PrimeNumberTheoremAnd.PerronFormula")
    subprocess.run(["lean", "-DwarningAsError=true", "-o", str(out / "PerronInversion.olean"),
                    "PerronInversion.lean"], cwd=root / "research" / "strong-pnt", env=env, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", "-o", str(out / "PerronDirichlet.olean"),
                    "PerronDirichlet.lean"], cwd=root / "research" / "strong-pnt", env=env, check=True)

    build("PrimeNumberTheoremAnd.StrongPNT")
    subprocess.run(["lean", "-DwarningAsError=true", "-o", str(out / "ZetaDisk.olean"),
                    "ZetaDisk.lean"], cwd=root / "research" / "strong-pnt", env=env, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", "-o", str(out / "PerronTails.olean"),
                    "PerronTails.lean"], cwd=root / "research" / "strong-pnt", env=env, check=True)
    src = root / "research" / "strong-pnt"
    for name in ("PerronRectangle", "SqrtOneInput", "PerronFixedStrip"):
        subprocess.run(["lean", "-DwarningAsError=true", "-o", str(out / (name + ".olean")),
                        name + ".lean"], cwd=src, env=env, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", "-o", str(out / "SqrtFixedStrip.olean"), "SqrtFixedStrip.lean"],
                   cwd=src, env=env, check=True)
