#!/usr/bin/env bash
# GearMesh2DTest/Verified*.lean を作り直す。
# `GearCad/Verify.lean`（証明義務の生成側）を変えたら実行する。
set -euo pipefail
cd "$(dirname "$0")/.."
lake build gearcad
gen() {
  local out=$1 ns=$2 note=$3; shift 3
  .lake/build/bin/gearcad verify "$@" --out "$out"
  python3 - "$out" "$ns" "$note" <<'PY'
import sys
f, ns, note = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(f).read()
s = s.replace('namespace GearCadVerified', 'namespace ' + ns).replace('end GearCadVerified', 'end ' + ns)
s = s.replace('# gearcad verify が生成した検証ファイル',
  '# gearcad verify が生成した検証ファイル（' + note + '''）

**このファイルは `gearcad verify` の出力をそのままコミットしたもの。** 手で編集せず、
生成側（`GearCad/Verify.lean`）を変えたら `scripts/regen-verified.sh` で作り直す。
`lake build` がこのファイルを通すことで、パラメータから証明義務を作って Lean に
通すまでの経路全体が回帰検査される。''', 1)
s = '''/-
Copyright (c) 2026 GearMesh2D contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GearMesh2D contributors
-/
''' + s
i = s.index('/-!'); j = s.index('-/', i) + 2
s = s[:j] + '\n\nset_option linter.style.longLine false' + s[j:]
open(f, 'w').write(s)
PY
}
gen GearMesh2DTest/VerifiedStandard.lean GearCadVerifiedStandard '標準歯ペア（`x = 0`）' \
  --m 2 --z1 20 --z2 40 --alpha 20
gen GearMesh2DTest/VerifiedAngleShift.lean GearCadVerifiedAngleShift '角度転位ペア（`x₁ = x₂ = 0.3`）' \
  --m 2 --z1 20 --z2 40 --alpha 20 --x1 0.3 --x2 0.3
gen GearMesh2DTest/VerifiedProcess.lean GearCadVerifiedProcess \
  '歯厚減少と工程公差つき' \
  --m 2 --z1 20 --z2 40 --alpha 20 --ds 0.05 --Lr 0.1 --Lp 0.01 --da -0.005 --Fp 0.002
echo "regenerated"
