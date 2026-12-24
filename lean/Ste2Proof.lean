import Generated.Ste2
import SteSpec

open Aeneas Aeneas.Std

namespace SteProof

-- Rust の入力（i64 の 2 次元の Vec）を、正本の Array2（実数）に直す
noncomputable def toArray2 (a : alloc.vec.Vec (alloc.vec.Vec Std.I64)) : SteSpec.Array2 :=
  a.val.map (fun row => row.val.map (fun x => (x.val : ℝ)))

-- Rust の ste が値 rustResult を返したなら、rustResult.num / rustResult.den は正本の ste と等しい
-- 数学の形: ∀ p t r, RustSTE(p, t) = ok(r) → r.num / r.den = SpecSTE(toArray2 p, toArray2 t)
--   （p = pred, t = truth, r = rustResult）
theorem ste_eq_spec :
    ∀ (pred truth : alloc.vec.Vec (alloc.vec.Vec Std.I64))
      (rustResult : ste.ste_2.Ratio),
      ste.ste_2.ste pred truth = .ok rustResult →
        (rustResult.num.val : ℝ) / (rustResult.den.val : ℝ) =
          SteSpec.ste (toArray2 pred) (toArray2 truth) := by
  intro pred truth rustResult hRustReturns
  sorry

end SteProof
