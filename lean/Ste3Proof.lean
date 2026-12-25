import BigProof
import F64
import SteSpec

open Aeneas Aeneas.Std BigProof

namespace Ste3Proof

/-! ## Rust の値が表す数 -/

-- Rust の Value（符号・整数・2 の何乗）が表す数
noncomputable def value (v : ste.ste_3.Value) : ℝ :=
  (if v.negative then (-1 : ℝ) else 1) * (v.integer.val : ℝ) * (2 : ℝ) ^ v.exponent.val
    / (2 : ℝ) ^ 1075

-- 表の全体に value を使う
noncomputable def values (a : alloc.vec.Vec (alloc.vec.Vec ste.ste_3.Value)) : SteSpec.Array2 :=
  a.val.map (fun row => row.val.map value)

-- Rust の分数が表す数
noncomputable def ratioVal (r : ste.ste_3.Ratio) : ℝ := (big r.num : ℝ) / (big r.den : ℝ)

/-! ## f64 のビット列の分け方 -/

section Bits
open Float.Model UnpackedFloat

theorem mantissa_val (b : BitVec 64) :
    (unpackMantissa (spec := Format.binary64) b).toNat = b.toNat % 2 ^ 52 := by
  show (b.toNat >>> 0) % 2 ^ 52 = _
  rw [Nat.shiftRight_zero]

theorem exponent_val (b : BitVec 64) :
    (unpackExponent (spec := Format.binary64) b).toNat = b.toNat / 2 ^ 52 % 2 ^ 11 := by
  show (b.toNat >>> 52) % 2 ^ 11 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem sign_iff (b : BitVec 64) :
    Sign.ofBitVec (unpackSign (spec := Format.binary64) b) = .negative ↔ b.toNat / 2 ^ 63 = 1 := by
  have hs : (unpackSign (spec := Format.binary64) b).toNat = b.toNat / 2 ^ 63 % 2 ^ 1 := by
    show (b.toNat >>> 63) % 2 ^ 1 = _
    rw [Nat.shiftRight_eq_div_pow]
  have hlt : b.toNat / 2 ^ 63 < 2 := by have := b.isLt; omega
  unfold Sign.ofBitVec
  split_ifs with h
  · have h' : (unpackSign (spec := Format.binary64) b).toNat = 0 := by rw [h]; rfl
    constructor
    · intro hc; cases hc
    · intro h1; omega
  · have h' : (unpackSign (spec := Format.binary64) b).toNat ≠ 0 := by
      intro h0; exact h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    constructor
    · intro _; omega
    · intro _; rfl

theorem zpow_shift (e : ℕ) : (2 : ℝ) ^ ((e : ℤ) - 1075) = 2 ^ e / 2 ^ 1075 := by
  rw [show (1075 : ℤ) = ((1075 : ℕ) : ℤ) from rfl, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_natCast, zpow_natCast]

-- 指数の欄が 0 のとき
theorem toReal_subnormal (b : BitVec 64) (h0 : b.toNat / 2 ^ 52 % 2 ^ 11 = 0) :
    F64.toReal b = (if b.toNat / 2 ^ 63 = 1 then (-1 : ℝ) else 1)
      * ((b.toNat % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ 1 / (2 : ℝ) ^ 1075 := by
  have h1 : unpackExponent (spec := Format.binary64) b ≠ -1#_ := by
    intro heq
    have := exponent_val b
    rw [heq, h0] at this
    exact absurd this (by decide)
  have h2 : unpackExponent (spec := Format.binary64) b = 0#_ :=
    BitVec.eq_of_toNat_eq (by rw [exponent_val, h0]; rfl)
  by_cases hm : unpackMantissa (spec := Format.binary64) b = 0#_
  · have hm0 : b.toNat % 2 ^ 52 = 0 := by rw [← mantissa_val, hm]; rfl
    have key : F64.toReal b = 0 := by
      unfold F64.toReal UnpackedFloat.unpack
      dsimp only
      rw [ite_eq_right h1, ite_eq_left h2, dite_eq_left hm]
    rw [key, hm0, Nat.cast_zero, mul_zero, zero_mul, zero_div]
  · have key : F64.toReal b =
        (if Sign.ofBitVec (unpackSign (spec := Format.binary64) b) = .negative
          then (-1 : ℝ) else 1)
        * ((unpackMantissa (spec := Format.binary64) b).toNat : ℝ)
        * (2 : ℝ) ^ (((unpackExponent (spec := Format.binary64) b).toNat : ℤ) - 1075 + 1) := by
      unfold F64.toReal UnpackedFloat.unpack
      dsimp only
      rw [ite_eq_right h1, ite_eq_left h2, dite_eq_right hm]
      rfl
    rw [key, mantissa_val, exponent_val, h0,
      show (((0 : ℕ) : ℤ) - 1075 + 1) = ((1 : ℕ) : ℤ) - 1075 by norm_num, zpow_shift]
    simp only [sign_iff]
    rw [mul_div_assoc]

-- 指数の欄が 0 でも 2047 でもないとき
theorem toReal_normal (b : BitVec 64) (h0 : b.toNat / 2 ^ 52 % 2 ^ 11 ≠ 0)
    (h : b.toNat / 2 ^ 52 % 2 ^ 11 ≠ 2047) :
    F64.toReal b = (if b.toNat / 2 ^ 63 = 1 then (-1 : ℝ) else 1)
      * ((b.toNat % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (b.toNat / 2 ^ 52 % 2 ^ 11)
      / (2 : ℝ) ^ 1075 := by
  have h1 : unpackExponent (spec := Format.binary64) b ≠ -1#_ := by
    intro heq; apply h; rw [← exponent_val, heq]; rfl
  have h2 : unpackExponent (spec := Format.binary64) b ≠ 0#_ := by
    intro heq; apply h0; rw [← exponent_val, heq]; rfl
  have key : F64.toReal b =
      (if Sign.ofBitVec (unpackSign (spec := Format.binary64) b) = .negative
        then (-1 : ℝ) else 1)
      * ((1#1 ++ unpackMantissa (spec := Format.binary64) b).toNat : ℝ)
      * (2 : ℝ) ^ (((unpackExponent (spec := Format.binary64) b).toNat : ℤ) - 1075) := by
    unfold F64.toReal UnpackedFloat.unpack
    dsimp only
    rw [ite_eq_right h1, ite_eq_right h2]
    rfl
  have hnat : (1#1 ++ unpackMantissa (spec := Format.binary64) b).toNat
      = b.toNat % 2 ^ 52 + 2 ^ 52 := by
    rw [BitVec.toNat_append_eq_mul_add, mantissa_val, add_comm]
    rfl
  rw [key, hnat, exponent_val, zpow_shift]
  simp only [sign_iff]
  rw [mul_div_assoc]

end Bits

/-! ## 読み込み側: f64 を値に直す -/

-- decode が値 v を返したなら、v が表す数は、ビット列が f64 として表す値と等しい
theorem decode_eq_spec :
    ∀ (bits : Std.U64) (v : ste.ste_3.Value),
      ste.ste_3.decode bits = .ok v → value v = F64.toReal bits.bv := by
  intro bits v h
  unfold ste.ste_3.decode at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨exponent, hex, h⟩ := bind_ok_inv h
  obtain ⟨fraction, hfr, h⟩ := bind_ok_inv h
  obtain ⟨u, hu, h⟩ := bind_ok_inv h
  have l63 : (9223372036854775808#u64).val = 2 ^ 63 := by rfl
  have l52 : (4503599627370496#u64).val = 2 ^ 52 := by rfl
  have l11 : (2048#u64).val = 2 ^ 11 := by rfl
  have one : (1#u64).val = 1 := by rfl
  have ei := div_val (by rw [l63]; norm_num) hi
  have ei1 := div_val (by rw [l52]; norm_num) hi1
  have eex := rem_val (by rw [l11]; norm_num) hex
  have efr := rem_val (by rw [l52]; norm_num) hfr
  rw [l63] at ei
  rw [l52] at ei1 efr
  rw [l11, ei1] at eex
  have hbits : bits.bv.toNat = bits.val := rfl
  have hne : exponent.val ≠ 2047 := by
    intro heq
    have h2047 : exponent = 2047#u64 :=
      (UScalar.eq_equiv exponent 2047#u64).mpr (by rw [heq]; rfl)
    rw [h2047] at hu
    simp [massert] at hu
  have hs : (decide (i = 1#u64) = true) ↔ bits.val / 2 ^ 63 = 1 := by
    rw [decide_eq_true_eq, UScalar.eq_equiv, ei, one]
  split_ifs at h with h0
  · simp only [Result.ok.injEq] at h
    subst h
    have h0' : exponent.val = 0 := by rw [h0]; rfl
    rw [toReal_subnormal bits.bv (by rw [hbits, ← eex]; exact h0'), hbits, ← efr]
    simp only [value, hs, one]
  · obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    simp only [Result.ok.injEq] at h
    subst h
    have h0' : exponent.val ≠ 0 := by
      intro hz; apply h0
      exact (UScalar.eq_equiv exponent 0#u64).mpr (by rw [hz]; rfl)
    have ei2 := add_val hi2
    rw [l52] at ei2
    rw [toReal_normal bits.bv (by rw [hbits, ← eex]; exact h0')
      (by rw [hbits, ← eex]; exact hne), hbits, ← efr, ← eex, ← ei2]
    simp only [value, hs]

/-! ## 汎用の補題 -/

theorem usize_cast_u64_val (i : Std.Usize) : (UScalar.cast .U64 i).val = i.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ UScalarTy.U64.numBits := by
    apply Nat.pow_le_pow_right (by norm_num)
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  exact lt_of_lt_of_le i.hBounds h2

theorem vec_len_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v

theorem zip_all_eq_iff {α : Type} : ∀ (l1 l2 : List α), l1.length = l2.length →
    ((∀ q ∈ List.zip l1 l2, q.1 = q.2) ↔ l1 = l2)
  | [], [], _ => by simp
  | a :: xs, b :: ys, h => by
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.cons.injEq]
      rw [zip_all_eq_iff xs ys (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

-- 値を返すだけの関数 g で回す anyM は、List.any と同じ値を返す
theorem anyM_ok_of_pure {α : Type} (g : α → Result Bool) (p : α → Bool)
    (hg : ∀ a, g a = .ok (p a)) : ∀ (l : List α), List.anyM g l = .ok (l.any p)
  | [] => by simp [List.anyM, pure_tc_eq]
  | a :: xs => by
      simp only [List.anyM, hg a, bind_tc_ok, List.any_cons]
      cases hpa : p a
      · simpa using anyM_ok_of_pure g p hg xs
      · simp [pure_tc_eq]

-- usize の Vec の「!=」が false を返すのは、2 つの Vec が等しいとき
theorem vec_ne_usize_ok {v w : alloc.vec.Vec Std.Usize} {b : Bool}
    (h : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqUsize v w = .ok b) :
    (b = false ↔ v.val = w.val) := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne at h
  split_ifs at h with hlen
  · rw [anyM_ok_of_pure _ (fun q => core.cmp.impls.PartialEqUsize.ne q.1 q.2)
      (by intro q; obtain ⟨x0, x1⟩ := q; rfl)] at h
    simp only [Result.ok.injEq] at h
    subst h
    rw [← zip_all_eq_iff v.val w.val hlen]
    simp only [List.any_eq_false, core.cmp.impls.PartialEqUsize.ne, Bool.not_eq_true,
      decide_eq_false_iff_not, not_not]
  · simp only [Result.ok.injEq] at h
    subst h
    constructor
    · intro h; simp at h
    · intro heq; exact absurd (by simp [heq]) hlen

/-! ## ste の補題（Rust の関数ごと） -/

theorem add_ratio_ok {a b c : ste.ste_3.Ratio} (h : ste.ste_3.add_ratio a b = .ok c)
    (ha : big a.den ≠ 0) (hb : big b.den ≠ 0) :
    big c.den ≠ 0 ∧ ratioVal c = ratioVal a + ratioVal b := by
  unfold ste.ste_3.add_ratio at h
  obtain ⟨v, hv, h⟩ := bind_ok_inv h
  obtain ⟨v1, hv1, h⟩ := bind_ok_inv h
  obtain ⟨v2, hv2, h⟩ := bind_ok_inv h
  obtain ⟨v3, hv3, h⟩ := bind_ok_inv h
  simp only [Result.ok.injEq] at h
  subst h
  have ha' : (big a.den : ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (big b.den : ℝ) ≠ 0 := by exact_mod_cast hb
  refine ⟨?_, ?_⟩
  · show big v3 ≠ 0
    rw [mul_ok hv3]; exact Nat.mul_ne_zero ha hb
  · show (big v2 : ℝ) / (big v3 : ℝ) = ratioVal a + ratioVal b
    unfold ratioVal
    rw [add_ok hv2, mul_ok hv3, mul_ok hv, mul_ok hv1, div_add_div _ _ ha' hb']
    push_cast
    ring

-- 同じ 2 の何乗か（K）でくくった 2 つの値の elementSmape では、K が打ち消し合う
theorem elementSmape_scaled (np nt : Bool) (a b K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 < K) :
    SteSpec.elementSmape ((if np then (-1 : ℝ) else 1) * a * K)
        ((if nt then (-1 : ℝ) else 1) * b * K)
      = if a + b = 0 then 0 else (if np = nt then |a - b| else a + b) / (a + b) := by
  have h1 : |(if np then (-1 : ℝ) else 1) * a * K| = a * K := by
    cases np <;> simp [abs_mul, abs_of_nonneg ha, abs_of_pos hK]
  have h2 : |(if nt then (-1 : ℝ) else 1) * b * K| = b * K := by
    cases nt <;> simp [abs_mul, abs_of_nonneg hb, abs_of_pos hK]
  have hsub : |(a - b) * K| = |a - b| * K := by rw [abs_mul, abs_of_pos hK]
  have hadd : |(a + b) * K| = (a + b) * K := abs_of_nonneg (by positivity)
  have h3 : |(if np then (-1 : ℝ) else 1) * a * K - (if nt then (-1 : ℝ) else 1) * b * K|
      = (if np = nt then |a - b| else a + b) * K := by
    cases np <;> cases nt
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hsub]; congr 1; ring
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hadd]; congr 1; ring
    · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hadd, ← abs_neg]; congr 1; ring
    · simp only [↓reduceIte]
      rw [← hsub, ← abs_neg]; congr 1; ring
  unfold SteSpec.elementSmape
  rw [h1, h2, h3, ← add_mul]
  by_cases hz : a + b = 0
  · simp [hz]
  · rw [ite_eq_right (mul_ne_zero hz hK.ne'), ite_eq_right hz, mul_div_mul_right _ _ hK.ne']

theorem element_smape_ok {p t : ste.ste_3.Value} {r : ste.ste_3.Ratio}
    (h : ste.ste_3.element_smape p t = .ok r) :
    big r.den ≠ 0 ∧ ratioVal r = SteSpec.elementSmape (value p) (value t) := by
  unfold ste.ste_3.element_smape at h
  obtain ⟨least, _, h⟩ := bind_ok_inv h
  obtain ⟨v, hv, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨pa, hpa, h⟩ := bind_ok_inv h
  obtain ⟨v1, hv1, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨ta, hta, h⟩ := bind_ok_inv h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  obtain ⟨z, hz, h⟩ := bind_ok_inv h
  have epa : big pa = p.integer.val * 2 ^ i.val := by rw [double_ok hpa, from_u64_ok hv]
  have eta : big ta = t.integer.val * 2 ^ i1.val := by rw [double_ok hta, from_u64_ok hv1]
  have ei := sub_val hi
  have ei1 := sub_val hi1
  have ezero := is_zero_ok hz
  obtain ⟨K, eK⟩ : ∃ K : ℝ, K = (2 : ℝ) ^ least.val / (2 : ℝ) ^ 1075 := ⟨_, rfl⟩
  have hpow : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun n => pow_pos (by norm_num) n
  have hK : 0 < K := by rw [eK]; exact div_pos (hpow _) (hpow _)
  have vp : value p = (if p.negative then (-1 : ℝ) else 1) * (big pa : ℝ) * K := by
    unfold value
    rw [eK, epa, ei, pow_add]
    generalize (2 : ℝ) ^ 1075 = M
    push_cast; ring
  have vt : value t = (if t.negative then (-1 : ℝ) else 1) * (big ta : ℝ) * K := by
    unfold value
    rw [eK, eta, ei1, pow_add]
    generalize (2 : ℝ) ^ 1075 = M
    push_cast; ring
  have hsum : (big pa : ℝ) + (big ta : ℝ) = (big d : ℝ) := by rw [add_ok hd]; push_cast; rfl
  rw [vp, vt, elementSmape_scaled _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hK, hsum]
  split_ifs at h with hz1 hs
  · obtain ⟨v2, hv2, h⟩ := bind_ok_inv h
    obtain ⟨v3, hv3, h⟩ := bind_ok_inv h
    simp only [Result.ok.injEq] at h
    subst h
    have hd0 : big d = 0 := ezero.mp hz1
    refine ⟨?_, ?_⟩
    · show big v3 ≠ 0
      rw [from_u64_ok hv3]; simp
    · show (big v2 : ℝ) / (big v3 : ℝ) = _
      rw [from_u64_ok hv2, hd0]; simp
  · obtain ⟨v2, hv2, h⟩ := bind_ok_inv h
    simp only [Result.ok.injEq] at h
    subst h
    have hd0 : big d ≠ 0 := fun h0 => hz1 (ezero.mpr h0)
    have hdR : (big d : ℝ) ≠ 0 := by exact_mod_cast hd0
    refine ⟨hd0, ?_⟩
    have e2 : (big v2 : ℝ) = |(big pa : ℝ) - (big ta : ℝ)| := by
      have hint := abs_diff_ok hv2
      have hreal : ((big v2 : ℤ) : ℝ) = ((|(big pa : ℤ) - (big ta : ℤ)| : ℤ) : ℝ) := by rw [hint]
      push_cast at hreal
      exact hreal
    show (big v2 : ℝ) / (big d : ℝ) = _
    rw [ite_eq_right hdR, ite_eq_left hs, e2]
  · simp only [Result.ok.injEq] at h
    subst h
    have hd0 : big d ≠ 0 := fun h0 => hz1 (ezero.mpr h0)
    have hdR : (big d : ℝ) ≠ 0 := by exact_mod_cast hd0
    refine ⟨hd0, ?_⟩
    show (big d : ℝ) / (big d : ℝ) = _
    rw [ite_eq_right hdR, ite_eq_right hs]

-- smape のループ: 添字 i から先の要素の elementSmape を、s に足し込んだ値を返す
theorem smape_loop_ok (pr tr : alloc.vec.Vec ste.ste_3.Value) :
    ∀ (n : ℕ) (s : ste.ste_3.Ratio) (i : Std.Usize) (r : ste.ste_3.Ratio),
      pr.val.length - i.val = n → big s.den ≠ 0 →
      ste.ste_3.smape_loop pr tr s i = .ok r →
      big r.den ≠ 0 ∧ ratioVal r = ratioVal s +
        (List.zipWith (fun x y => SteSpec.elementSmape (value x) (value y))
          (pr.val.drop i.val) (tr.val.drop i.val)).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s i r hn hs h
  unfold ste.ste_3.smape_loop at h
  unfold loop at h
  obtain ⟨c, hc, h⟩ := bind_raw_ok_inv h
  simp only at hc
  unfold ste.ste_3.smape_loop.body at hc
  simp only at hc
  split_ifs at hc with h1 h2
  · have h1' : i.val < pr.val.length := by simpa using h1
    have h2' : i.val < tr.val.length := by simpa using h2
    obtain ⟨x, hx, hc⟩ := bind_ok_inv hc
    obtain ⟨y, hy, hc⟩ := bind_ok_inv hc
    obtain ⟨e, he, hc⟩ := bind_ok_inv hc
    obtain ⟨s1, hs1, hc⟩ := bind_ok_inv hc
    obtain ⟨i3, hi3, hc⟩ := bind_ok_inv hc
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only at h
    have hloop : ste.ste_3.smape_loop pr tr s1 i3 = .ok r := h
    have ei3 : i3.val = i.val + 1 := by rw [add_val hi3]; simp
    obtain ⟨he0, heV⟩ := element_smape_ok he
    obtain ⟨hs10, hs1V⟩ := add_ratio_ok hs1 hs he0
    obtain ⟨hr0, hrV⟩ := ih (pr.val.length - i3.val) (by omega) s1 i3 r rfl hs10 hloop
    refine ⟨hr0, ?_⟩
    obtain ⟨hxl, hxv⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hx)
    obtain ⟨hyl, hyv⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hy)
    rw [ei3] at hrV
    rw [hrV, hs1V, heV, List.drop_eq_getElem_cons hxl, List.drop_eq_getElem_cons hyl, hxv, hyv]
    simp only [List.zipWith_cons_cons, List.sum_cons]
    ring
  · have h2' : ¬ i.val < tr.val.length := by simpa using h2
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨hs, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega : tr.val.length ≤ i.val)]
    simp
  · have h1' : ¬ i.val < pr.val.length := by simpa using h1
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨hs, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega : pr.val.length ≤ i.val)]
    simp

theorem ratioVal_zero {v w : alloc.vec.Vec Std.U32} (h : ste.ste_3.from_u64 0#u64 = .ok v) :
    ratioVal { num := v, den := w } = 0 := by
  show (big v : ℝ) / (big w : ℝ) = 0
  rw [from_u64_ok h]; simp

theorem from_one_ne {w : alloc.vec.Vec Std.U32} (h : ste.ste_3.from_u64 1#u64 = .ok w) :
    big w ≠ 0 := by
  rw [from_u64_ok h]; simp

theorem smape_ok {pr tr : alloc.vec.Vec ste.ste_3.Value} {r : ste.ste_3.Ratio}
    (h : ste.ste_3.smape pr tr = .ok r) :
    big r.den ≠ 0 ∧ ratioVal r = SteSpec.smape (pr.val.map value) (tr.val.map value) := by
  unfold ste.ste_3.smape at h
  obtain ⟨v, hv, h⟩ := bind_ok_inv h
  obtain ⟨v1, hv1, h⟩ := bind_ok_inv h
  simp only at h
  unfold SteSpec.smape
  rw [List.zipWith_map, List.length_map]
  split_ifs at h with hemp
  · simp only [Result.ok.injEq] at h
    subst h
    have hlen : pr.val.length = 0 := by rw [← vec_len_val, hemp]; simp
    refine ⟨from_one_ne hv1, ?_⟩
    rw [ratioVal_zero hv, List.eq_nil_of_length_eq_zero hlen]
    simp
  · have hlen : pr.val.length ≠ 0 := by
      intro h0; apply hemp
      exact (UScalar.eq_equiv _ 0#usize).mpr (by rw [vec_len_val, h0]; simp)
    obtain ⟨sum, hsum, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    obtain ⟨v2, hv2, h⟩ := bind_ok_inv h
    obtain ⟨v3, hv3, h⟩ := bind_ok_inv h
    simp only [Result.ok.injEq] at h
    subst h
    simp only [lift, Result.ok.injEq] at hi2
    subst hi2
    obtain ⟨hs0, hsV⟩ := smape_loop_ok pr tr _ _ 0#usize sum rfl (from_one_ne hv1) hsum
    rw [ratioVal_zero hv] at hsV
    have e3 : big v3 = big sum.den * pr.val.length := by
      rw [mul_ok hv3, from_u64_ok hv2, usize_cast_u64_val, vec_len_val]
    refine ⟨?_, ?_⟩
    · show big v3 ≠ 0
      rw [e3]; exact Nat.mul_ne_zero hs0 hlen
    · show (big sum.num : ℝ) / (big v3 : ℝ) = _
      rw [e3, Nat.cast_mul, ← div_div]
      change ratioVal sum / _ = _
      rw [hsV]
      simp

-- shape のループ: 添字 i から先の行の長さを、result の後ろに足した Vec を返す
theorem shape_loop_ok (a : alloc.vec.Vec (alloc.vec.Vec ste.ste_3.Value)) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.Usize) (i : Std.Usize)
      (res : alloc.vec.Vec Std.Usize),
      a.val.length - i.val = n →
      ste.ste_3.shape_loop a result i = .ok res →
      res.val.map (·.val) =
        result.val.map (·.val) ++ (a.val.drop i.val).map (fun row => row.val.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro result i res hn h
  unfold ste.ste_3.shape_loop at h
  unfold loop at h
  obtain ⟨c, hc, h⟩ := bind_raw_ok_inv h
  simp only at hc
  unfold ste.ste_3.shape_loop.body at hc
  simp only at hc
  split_ifs at hc with h1
  · have h1' : i.val < a.val.length := by simpa using h1
    obtain ⟨v, hv, hc⟩ := bind_ok_inv hc
    obtain ⟨result1, hr1, hc⟩ := bind_ok_inv hc
    obtain ⟨i3, hi3, hc⟩ := bind_ok_inv hc
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only at h
    have hloop : ste.ste_3.shape_loop a result1 i3 = .ok res := h
    have ei3 : i3.val = i.val + 1 := by rw [add_val hi3]; simp
    have hr := ih (a.val.length - i3.val) (by omega) result1 i3 res rfl hloop
    obtain ⟨hvl, hvv⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hv)
    rw [hr, vec_push_ok hr1, ei3, List.drop_eq_getElem_cons hvl, hvv]
    simp
  · have h1' : ¬ i.val < a.val.length := by simpa using h1
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only [Result.ok.injEq] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega : a.val.length ≤ i.val)]
    simp

theorem shape_ok {a : alloc.vec.Vec (alloc.vec.Vec ste.ste_3.Value)}
    {v : alloc.vec.Vec Std.Usize} (h : ste.ste_3.shape a = .ok v) :
    v.val.map (·.val) = SteSpec.shape (values a) := by
  unfold ste.ste_3.shape at h
  obtain ⟨result, hr, h⟩ := bind_ok_inv h
  rw [shape_loop_ok a _ _ _ v rfl h, vec_push_ok hr]
  simp [SteSpec.shape, values]

-- ste のループ: 添字 i から先の行の smape を、s に足し込んだ値を返す
theorem ste_loop_ok (pred truth : alloc.vec.Vec (alloc.vec.Vec ste.ste_3.Value)) :
    ∀ (n : ℕ) (s : ste.ste_3.Ratio) (i : Std.Usize) (r : ste.ste_3.Ratio),
      pred.val.length - i.val = n → big s.den ≠ 0 →
      ste.ste_3.ste_loop pred truth s i = .ok r →
      big r.den ≠ 0 ∧ ratioVal r = ratioVal s +
        (List.zipWith (fun r1 r2 => SteSpec.smape (r1.val.map value) (r2.val.map value))
          (pred.val.drop i.val) (truth.val.drop i.val)).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s i r hn hs h
  unfold ste.ste_3.ste_loop at h
  unfold loop at h
  obtain ⟨c, hc, h⟩ := bind_raw_ok_inv h
  simp only at hc
  unfold ste.ste_3.ste_loop.body at hc
  simp only at hc
  split_ifs at hc with h1 h2
  · have h1' : i.val < pred.val.length := by simpa using h1
    have h2' : i.val < truth.val.length := by simpa using h2
    obtain ⟨x, hx, hc⟩ := bind_ok_inv hc
    obtain ⟨y, hy, hc⟩ := bind_ok_inv hc
    obtain ⟨e, he, hc⟩ := bind_ok_inv hc
    obtain ⟨s1, hs1, hc⟩ := bind_ok_inv hc
    obtain ⟨i3, hi3, hc⟩ := bind_ok_inv hc
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only at h
    have hloop : ste.ste_3.ste_loop pred truth s1 i3 = .ok r := h
    have ei3 : i3.val = i.val + 1 := by rw [add_val hi3]; simp
    obtain ⟨he0, heV⟩ := smape_ok he
    obtain ⟨hs10, hs1V⟩ := add_ratio_ok hs1 hs he0
    obtain ⟨hr0, hrV⟩ := ih (pred.val.length - i3.val) (by omega) s1 i3 r rfl hs10 hloop
    refine ⟨hr0, ?_⟩
    obtain ⟨hxl, hxv⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hx)
    obtain ⟨hyl, hyv⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hy)
    rw [ei3] at hrV
    rw [hrV, hs1V, heV, List.drop_eq_getElem_cons hxl, List.drop_eq_getElem_cons hyl, hxv, hyv]
    simp only [List.zipWith_cons_cons, List.sum_cons]
    ring
  · have h2' : ¬ i.val < truth.val.length := by simpa using h2
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨hs, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega : truth.val.length ≤ i.val)]
    simp
  · have h1' : ¬ i.val < pred.val.length := by simpa using h1
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only [Result.ok.injEq] at h
    subst h
    refine ⟨hs, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega : pred.val.length ≤ i.val)]
    simp

/-! ## ste の定理 -/

-- ste が分数 r を返したなら、r は、仕様の ste と等しい。f64 は出てこない
theorem ste_eq_spec :
    ∀ (pred truth : alloc.vec.Vec (alloc.vec.Vec ste.ste_3.Value)) (r : ste.ste_3.Ratio),
      ste.ste_3.ste pred truth = .ok r →
        (big r.num : ℝ) / (big r.den : ℝ) = SteSpec.ste (values pred) (values truth) := by
  intro pred truth r h
  change ratioVal r = _
  unfold ste.ste_3.ste at h
  obtain ⟨s, hs, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  have hne := vec_ne_usize_ok hb
  have hshape : s.val = s1.val ↔ SteSpec.shape (values pred) = SteSpec.shape (values truth) := by
    rw [← shape_ok hs, ← shape_ok hs1]
    constructor
    · intro heq; rw [heq]
    · intro heq
      exact List.map_injective_iff.mpr (fun x y hxy => (UScalar.eq_equiv x y).mpr hxy) heq
  unfold SteSpec.ste
  split_ifs at h with hb'
  · obtain ⟨v2, hv2, h⟩ := bind_ok_inv h
    simp only [Result.ok.injEq] at h
    subst h
    have hdiff : SteSpec.shape (values pred) ≠ SteSpec.shape (values truth) := by
      intro heq
      have := hne.mpr (hshape.mpr heq)
      simp [this] at hb'
    show (big v2 : ℝ) / (big v2 : ℝ) = _
    rw [from_u64_ok hv2]
    simp [hdiff]
  · have hb0 : b = false := by simpa using hb'
    have hsame := hshape.mp (hne.mp hb0)
    simp only [hsame, ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨v2, hv2, h⟩ := bind_ok_inv h
    obtain ⟨v3, hv3, h⟩ := bind_ok_inv h
    simp only at h
    split_ifs at h with hemp
    · simp only [Result.ok.injEq] at h
      subst h
      have hlen : pred.val.length = 0 := by rw [← vec_len_val, hemp]; simp
      rw [ratioVal_zero hv2]
      simp [values, List.eq_nil_of_length_eq_zero hlen]
    · obtain ⟨sum, hsum, h⟩ := bind_ok_inv h
      obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
      obtain ⟨v4, hv4, h⟩ := bind_ok_inv h
      obtain ⟨v5, hv5, h⟩ := bind_ok_inv h
      simp only [Result.ok.injEq] at h
      subst h
      simp only [lift, Result.ok.injEq] at hi2
      subst hi2
      obtain ⟨hs0, hsV⟩ := ste_loop_ok pred truth _ _ 0#usize sum rfl (from_one_ne hv3) hsum
      rw [ratioVal_zero hv2] at hsV
      have e5 : big v5 = big sum.den * pred.val.length := by
        rw [mul_ok hv5, from_u64_ok hv4, usize_cast_u64_val, vec_len_val]
      show (big sum.num : ℝ) / (big v5 : ℝ) = _
      rw [e5, Nat.cast_mul, ← div_div]
      change ratioVal sum / _ = _
      rw [hsV]
      simp [values, List.zipWith_map]

#print axioms decode_eq_spec
#print axioms ste_eq_spec

end Ste3Proof
