import GearCad.Spec
import GearCad.Curve
import GearCad.Svg
import GearCad.Dxf
import GearCad.Diagnostics
import GearCad.Verify
import GearCad.Json
import GearCad.Dsl

/-!
# GearCad

`GearMesh2D`（証明側、`ℝ`）に対応する Float の計算モデルと、作図（SVG / DXF）・
診断・Lean 検証ファイル生成をまとめたライブラリ。

`Real` は計算できないので作図には Float の写しが要り、Float では証明できないので
妥当性は Lean 側の定理で確かめる、という分担になっている。
-/
