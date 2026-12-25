import Mathlib

namespace F64

open Float.Model in
/-- f64 のビット列が表す値。符号・整数・指数への分け方は、Lean 本体の定義（`UnpackedFloat.unpack`）を使う。
無限大と NaN は、数でないので 0 とする。 -/
noncomputable def toReal (bits : BitVec 64) : ℝ :=
  match UnpackedFloat.unpack Format.binary64 bits with
  | .finite sign integer exponent _ =>
      (if sign = .negative then (-1 : ℝ) else 1) * (integer : ℝ) * (2 : ℝ) ^ exponent
  | _ => 0

end F64
