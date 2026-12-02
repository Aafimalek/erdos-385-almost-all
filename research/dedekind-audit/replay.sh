#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
phase="${1:-full}"
[[ "$phase" == full || "$phase" == prepare ]]
archive_dir="${ARCHIVE_DIR:-$root/downloads}"; mkdir -p "$archive_dir"
archive_dir="$(cd "$archive_dir" && pwd)"
workspace="$root/external"; mkdir -p "$workspace"
get() {
  local name="$1" upstream="$2" rev="$3" sha="$4" dst="$archive_dir/$1"
  if [[ ! -f "$dst" ]]; then
    curl -fLsS --retry 2 "https://codeload.github.com/$upstream/tar.gz/$rev" -o "$dst.partial"
    printf '%s  %s\n' "$sha" "$dst.partial" | sha256sum --strict -c -
    mv "$dst.partial" "$dst"
  fi
  printf '%s  %s\n' "$sha" "$dst" | sha256sum --strict -c -
}
get DedekindZetaZeroFree.tgz AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe fc3ac29ba95f232e45912b60f2f7b86b559d65eb2c2c25dba15a1c0e6a4c5086
get TauCeti.tgz TauCetiProject/TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0 7fc7312624aa4c18a45613705ee885cbe68c2d12becfc17bdfc211b7834a0ea6
get Architect.tar.gz YaelDillies/lean-architect b471dd8ff6d67365584217c059b8cd138b555ab6 14c4a66f31c7d76d63a257dc7ac4d810577ed65a912561f1261fc58d9b7b341a
get PrimeNumberTheoremAnd.tar.gz AlexKontorovich/PrimeNumberTheoremAnd 471f10c8164d59ed782680c5cd5d884e632e43c9 ce2702ba429cb70e096674eb1150cf58e740098ff2a849b6e840df395bbc9742
for pkg in DedekindZetaZeroFree TauCeti; do
  if [[ ! -d "$workspace/$pkg" ]]; then
    mkdir "$workspace/$pkg.partial"
    tar -xzf "$archive_dir/$pkg.tgz" -C "$workspace/$pkg.partial" --strip-components=1 --no-same-owner --no-same-permissions
    mv "$workspace/$pkg.partial" "$workspace/$pkg"
  fi
done
D="$workspace/DedekindZetaZeroFree"
if [[ -f "$root/base/lean-toolchain" ]]; then B="$root/base"; else B="$(cd "$root/../.." && pwd)"; fi
test -f "$B/research/strong-pnt/SqrtFixedStrip.lean"
# Replace only the fetch method for TauCeti, already checked above by source hash.
python3 - "$D" <<'PY'
import json, sys
from pathlib import Path
root = Path(sys.argv[1])
rev = 'd91980bdc255e6e50506be147ad9bcb88eb9fcc0'
pkg_file = root / 'lakefile.toml'
src = f'git = "https://github.com/TauCetiProject/TauCeti.git"\nrev = "{rev}"'
dst = 'path = "../TauCeti"'
text = pkg_file.read_text()
if src in text:
    assert text.count(src) == 1
    pkg_file.write_text(text.replace(src, dst))
else:
    assert text.count(dst) == 1
manifest_file = root / 'lake-manifest.json'
m = json.loads(manifest_file.read_text())
p = next(p for p in m['packages'] if p['name'] == 'TauCeti')
if p['type'] == 'git':
    assert p['rev'] == rev
    for k in ('url', 'rev', 'inputRev', 'subDir'):
        p.pop(k, None)
    p.update(type='path', dir='../TauCeti', copy=False)
    manifest_file.write_text(json.dumps(m, indent=2) + '\n')
else:
    assert p['type'] == 'path' and p['dir'] == '../TauCeti'
PY
grep -F '31 / 32 < s.re' "$D/DedekindZetaZeroFree/Main.lean"
if [[ "$phase" == prepare ]]; then exit 0; fi
(cd "$B"; [[ "$(lean --version)" == *"4.36.0"*"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]]
  lake exe cache get
  lake build +SqrtTwoInputs +ThetaFromStrongPsi
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  lake env python3 "$root/check-strong-pnt-retained.py" --archives "$archive_dir")
mkdir -p "$D/.lake" "$root/lib"
if [[ ! -e "$D/.lake/packages" ]]; then ln -s "$B/.lake/packages" "$D/.lake/packages"; fi
(cd "$D"; lake --fail-fast build +DedekindZetaZeroFree.Main)
export LEAN_PATH="$root/strong-pnt/lib:$root/lib:$D/.lake/build/lib/lean:$D/vendor/class-field-theory/.lake/build/lib/lean:$workspace/TauCeti/.lake/build/lib/lean:$B/.lake/build/lib/lean$(printf ':%s' "$B"/.lake/packages/*/.lake/build/lib/lean)"
cd "$root"
for name in RatDedekindAudit RatContinuationAudit AuditFinalDedekind; do
  lean -DwarningAsError=true -o "lib/$name.olean" "$name.lean" 2>&1 | tee "$name.replay.log"
done
sha256sum AuditFinalDedekind.lean lib/AuditFinalDedekind.olean > audit-final.passed
