import Generated.Ste2
import SteSpec

open Aeneas Aeneas.Std

namespace SteProof

-- Rust の入力（i64 の 2 次元の Vec）を、正本の Array2（実数）に直す
noncomputable def toArray2 (a : alloc.vec.Vec (alloc.vec.Vec Std.I64)) : SteSpec.Array2 :=
  a.val.map (fun row => row.val.map (fun x => (x.val : ℝ)))

/-! ## 汎用の補題（STE に依らない） -/

-- do の 1 行が値を返したなら、その前の式も値を返している
theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem bind_raw_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : Aeneas.Std.bind x f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem uscalar_add_ok {ty} {x y z : UScalar ty} (h : (HAdd.hAdd x y : Result (UScalar ty)) = .ok z) :
    z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem uscalar_mul_ok {ty} {x y z : UScalar ty} (h : (HMul.hMul x y : Result (UScalar ty)) = .ok z) :
    z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = x * y from rfl, h, Result.match.ok] at this
  exact this.2.1

theorem iscalar_add_ok {ty} {x y z : IScalar ty} (h : (HAdd.hAdd x y : Result (IScalar ty)) = .ok z) :
    z.val = x.val + y.val := by
  have := IScalar.add_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem iscalar_sub_ok {ty} {x y z : IScalar ty} (h : (HSub.hSub x y : Result (IScalar ty)) = .ok z) :
    z.val = x.val - y.val := by
  have := IScalar.sub_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem iscalar_neg_ok {ty} {x z : IScalar ty} (h : IScalar.neg x = .ok z) :
    z.val = - x.val := by
  have := IScalar.tryMk_eq ty (- x.val)
  rw [show IScalar.tryMk ty (- x.val) = IScalar.neg x from rfl, h, Result.match.ok] at this
  exact this.1

theorem i64_hcast_u128_val {x : Std.I64} (h0 : 0 ≤ x.val) :
    ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
  have := IScalar.hcast_inBounds_spec .U128 x ⟨h0, by scalar_tac⟩
  simpa only [lift, WP.spec_ok] using this

theorem usize_cast_u128_val (i : Std.Usize) : (UScalar.cast .U128 i).val = i.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h2 : 2 ^ UScalarTy.Usize.numBits < 2 ^ UScalarTy.U128.numBits := by
    apply Nat.pow_lt_pow_right (by norm_num)
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  exact lt_trans i.hBounds h2

theorem slice_index_ok {α : Type} {s : Slice α} {i : Std.Usize} {x : α}
    (h : Slice.index_usize s i = .ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  rw [Slice.getElem?_Usize_eq] at h
  cases hs : s.val[i.val]? with
  | none => rw [hs] at h; simp at h
  | some y => rw [hs] at h; simp only [Result.ok.injEq] at h; rw [h]

theorem vec_index_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x :=
  slice_index_ok (s := v.slice) h

theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem vec_push_ok {α : Type} {v w : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok w) : w.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h; simp
  · simp at h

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

/-! ## STE の補題（Rust の関数ごと） -/

-- i64 のリストを実数のリストに直す
noncomputable def toReals (l : List Std.I64) : List ℝ := l.map (fun x => (x.val : ℝ))

-- Rust の分数の値（実数）
noncomputable def ratioVal (r : ste.ste_2.Ratio) : ℝ := (r.num.val : ℝ) / (r.den.val : ℝ)

-- abs が値 y を返したなら、y は x の絶対値
theorem abs_ok {x y : Std.I64} (h : ste.ste_2.abs x = .ok y) : y.val = |x.val| := by
  unfold ste.ste_2.abs at h
  split_ifs at h with hneg
  · have hy := iscalar_neg_ok h
    have hx : x.val < 0 := by simpa using hneg
    rw [hy, abs_of_neg hx]
  · simp only [Result.ok.injEq] at h
    subst h
    have hx : ¬ x.val < 0 := by simpa using hneg
    rw [abs_of_nonneg (not_lt.mp hx)]

-- add が値 c を返したなら、c の値は a と b の値の和
theorem add_ok {a b c : ste.ste_2.Ratio} (h : ste.ste_2.add a b = .ok c)
    (ha : a.den.val ≠ 0) (hb : b.den.val ≠ 0) :
    c.den.val ≠ 0 ∧ ratioVal c = ratioVal a + ratioVal b := by
  unfold ste.ste_2.add at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  simp only [Result.ok.injEq] at h
  subst h
  have e0 := uscalar_mul_ok hi
  have e1 := uscalar_mul_ok hi1
  have e2 := uscalar_add_ok hi2
  have e3 := uscalar_mul_ok hi3
  refine ⟨?_, ?_⟩
  · show i3.val ≠ 0
    rw [e3]; exact Nat.mul_ne_zero ha hb
  · show (i2.val : ℝ) / (i3.val : ℝ) = ratioVal a + ratioVal b
    unfold ratioVal
    rw [e2, e3, e0, e1]
    have ha' : (a.den.val : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b.den.val : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    rw [div_add_div _ _ ha' hb']
    ring

-- element_smape が値 r を返したなら、r の値は正本の elementSmape
theorem element_smape_ok {p t : Std.I64} {r : ste.ste_2.Ratio}
    (h : ste.ste_2.element_smape p t = .ok r) :
    r.den.val ≠ 0 ∧ ratioVal r = SteSpec.elementSmape (p.val : ℝ) (t.val : ℝ) := by
  unfold ste.ste_2.element_smape at h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  have ea := abs_ok ha
  have eb := abs_ok hb
  have ed := iscalar_add_ok hd
  have hdv : d.val = |p.val| + |t.val| := by rw [ed, ea, eb]
  have edR : ((d.val : ℤ) : ℝ) = |(p.val : ℝ)| + |(t.val : ℝ)| := by
    rw [hdv]; push_cast; rfl
  unfold SteSpec.elementSmape
  try simp only at h
  split_ifs at h with hd0
  · simp only [Result.ok.injEq] at h
    subst h
    have hd0' : d.val = 0 := by rw [hd0]; simp
    have hz : |(p.val : ℝ)| + |(t.val : ℝ)| = 0 := by
      rw [← edR, hd0']; simp
    simp [ratioVal, hz]
  · have hd0' : d.val ≠ 0 := by
      intro h0; apply hd0; apply (IScalar.eq_equiv _ _).mpr; simpa using h0
    have hnz : |(p.val : ℝ)| + |(t.val : ℝ)| ≠ 0 := by
      rw [← edR]; exact_mod_cast hd0'
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    simp only [Result.ok.injEq] at h
    subst h
    simp only [lift, Result.ok.injEq] at hi4 hi5
    subst hi4 hi5
    have e2 := iscalar_sub_ok hi2
    have e3 := abs_ok hi3
    have h4 := i64_hcast_u128_val (x := i3) (by rw [e3]; exact abs_nonneg _)
    have h5 := i64_hcast_u128_val (x := d) (by rw [hdv]; positivity)
    have e4 : ((IScalar.hcast .U128 i3).val : ℝ) = |(p.val : ℝ) - (t.val : ℝ)| := by
      have : ((IScalar.hcast .U128 i3).val : ℝ) = ((i3.val : ℤ) : ℝ) := by
        rw [← h4]; norm_cast
      rw [this, e3, e2]; push_cast; rfl
    have e5 : ((IScalar.hcast .U128 d).val : ℝ) = |(p.val : ℝ)| + |(t.val : ℝ)| := by
      have : ((IScalar.hcast .U128 d).val : ℝ) = ((d.val : ℤ) : ℝ) := by
        rw [← h5]; norm_cast
      rw [this, edR]
    refine ⟨?_, ?_⟩
    · show (IScalar.hcast .U128 d).val ≠ 0
      intro h0
      apply hd0'
      have h5' := h5
      rw [h0] at h5'
      simpa using h5'.symm
    · show ((IScalar.hcast .U128 i3).val : ℝ) / ((IScalar.hcast .U128 d).val : ℝ) = _
      simp only [hnz, ↓reduceIte]
      rw [e4, e5]

-- smape のループ: 添字 i から先の要素の elementSmape を、s に足し込んだ値を返す
theorem smape_loop_ok (pr tr : Slice Std.I64) :
    ∀ (n : ℕ) (s : ste.ste_2.Ratio) (i : Std.Usize) (r : ste.ste_2.Ratio),
      pr.val.length - i.val = n → s.den.val ≠ 0 →
      ste.ste_2.smape_loop pr tr s i = .ok r →
      r.den.val ≠ 0 ∧ ratioVal r = ratioVal s +
        (List.zipWith (fun x y : Std.I64 => SteSpec.elementSmape (x.val : ℝ) (y.val : ℝ))
          (pr.val.drop i.val) (tr.val.drop i.val)).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s i r hn hs h
  unfold ste.ste_2.smape_loop at h
  unfold loop at h
  obtain ⟨c, hc, h⟩ := bind_raw_ok_inv h
  try simp only at hc
  unfold ste.ste_2.smape_loop.body at hc
  try simp only at hc
  split_ifs at hc with h1 h2
  · have h1' : i.val < pr.val.length := by simpa using h1
    have h2' : i.val < tr.val.length := by simpa using h2
    obtain ⟨x, hx, hc⟩ := bind_ok_inv hc
    obtain ⟨y, hy, hc⟩ := bind_ok_inv hc
    obtain ⟨e, he, hc⟩ := bind_ok_inv hc
    obtain ⟨s1, hs1, hc⟩ := bind_ok_inv hc
    obtain ⟨i5, hi5, hc⟩ := bind_ok_inv hc
    simp only [Result.ok.injEq] at hc
    subst hc
    try simp only at h
    have hloop : ste.ste_2.smape_loop pr tr s1 i5 = .ok r := h
    have ei5 : i5.val = i.val + 1 := by rw [uscalar_add_ok hi5]; simp
    obtain ⟨he0, heV⟩ := element_smape_ok he
    obtain ⟨hs10, hs1V⟩ := add_ok hs1 hs he0
    obtain ⟨hr0, hrV⟩ := ih (pr.val.length - i5.val) (by omega) s1 i5 r rfl hs10 hloop
    refine ⟨hr0, ?_⟩
    obtain ⟨hxl, hxv⟩ := List.getElem?_eq_some_iff.mp (slice_index_ok hx)
    obtain ⟨hyl, hyv⟩ := List.getElem?_eq_some_iff.mp (slice_index_ok hy)
    rw [ei5] at hrV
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

-- smape が値 r を返したなら、r の値は正本の smape
theorem smape_ok {pr tr : Slice Std.I64} {r : ste.ste_2.Ratio}
    (h : ste.ste_2.smape pr tr = .ok r) :
    r.den.val ≠ 0 ∧ ratioVal r = SteSpec.smape (toReals pr.val) (toReals tr.val) := by
  unfold ste.ste_2.smape at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  simp only [core.slice.Slice.is_empty, Result.ok.injEq] at hb
  subst hb
  try simp only at h
  unfold SteSpec.smape toReals
  rw [List.zipWith_map, List.length_map]
  split_ifs at h with hemp
  · simp only [Result.ok.injEq] at h
    subst h
    have hnil : pr.val = [] := by simpa using hemp
    simp [ratioVal, hnil]
  · have hlen : pr.val.length ≠ 0 := by simpa using hemp
    obtain ⟨sum, hsum, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    simp only [Result.ok.injEq] at h
    subst h
    simp only [lift, Result.ok.injEq] at hi1
    subst hi1
    obtain ⟨hs0, hsV⟩ := smape_loop_ok pr tr _ _ 0#usize sum rfl (by simp) hsum
    have hsV' : ratioVal sum =
        (List.zipWith (fun x y : Std.I64 => SteSpec.elementSmape (x.val : ℝ) (y.val : ℝ))
          pr.val tr.val).sum := by
      rw [hsV]; simp [ratioVal]
    have e2 := uscalar_mul_ok hi2
    rw [usize_cast_u128_val, Slice.len_val] at e2
    refine ⟨?_, ?_⟩
    · show i2.val ≠ 0
      rw [e2]; exact Nat.mul_ne_zero hs0 (by simpa using hlen)
    · show (sum.num.val : ℝ) / (i2.val : ℝ) = _
      rw [e2]
      push_cast
      rw [← div_div]
      unfold ratioVal at hsV'
      rw [hsV']
      all_goals (try simp)

-- shape のループ: 添字 i から先の行の長さを、result の後ろに足した Vec を返す
theorem shape_loop_ok (a : alloc.vec.Vec (alloc.vec.Vec Std.I64)) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.Usize) (i : Std.Usize)
      (res : alloc.vec.Vec Std.Usize),
      a.val.length - i.val = n →
      ste.ste_2.shape_loop a result i = .ok res →
      res.val.map (·.val) =
        result.val.map (·.val) ++ (a.val.drop i.val).map (fun row => row.val.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro result i res hn h
  unfold ste.ste_2.shape_loop at h
  unfold loop at h
  obtain ⟨c, hc, h⟩ := bind_raw_ok_inv h
  try simp only at hc
  unfold ste.ste_2.shape_loop.body at hc
  try simp only at hc
  split_ifs at hc with h1
  · have h1' : i.val < a.val.length := by simpa using h1
    obtain ⟨v, hv, hc⟩ := bind_ok_inv hc
    obtain ⟨result1, hr1, hc⟩ := bind_ok_inv hc
    obtain ⟨i3, hi3, hc⟩ := bind_ok_inv hc
    simp only [Result.ok.injEq] at hc
    subst hc
    try simp only at h
    have hloop : ste.ste_2.shape_loop a result1 i3 = .ok res := h
    have ei3 : i3.val = i.val + 1 := by rw [uscalar_add_ok hi3]; simp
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

-- shape が値 v を返したなら、v は正本の shape
theorem shape_ok {a : alloc.vec.Vec (alloc.vec.Vec Std.I64)} {v : alloc.vec.Vec Std.Usize}
    (h : ste.ste_2.shape a = .ok v) :
    v.val.map (·.val) = SteSpec.shape (toArray2 a) := by
  unfold ste.ste_2.shape at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  simp only [lift, Result.ok.injEq] at hy
  subst hy
  try simp only at h
  rw [shape_loop_ok a _ _ _ v rfl h]
  simp [SteSpec.shape, toArray2, alloc.slice.Slice.into_vec, alloc.vec.Vec.val,
    Aeneas.Std.Array.to_slice]

-- ste のループ: 添字 i から先の行の smape を、s に足し込んだ値を返す
theorem ste_loop_ok (pred truth : alloc.vec.Vec (alloc.vec.Vec Std.I64)) :
    ∀ (n : ℕ) (s : ste.ste_2.Ratio) (i : Std.Usize) (r : ste.ste_2.Ratio),
      pred.val.length - i.val = n → s.den.val ≠ 0 →
      ste.ste_2.ste_loop pred truth s i = .ok r →
      r.den.val ≠ 0 ∧ ratioVal r = ratioVal s +
        (List.zipWith
          (fun r1 r2 : alloc.vec.Vec Std.I64 => SteSpec.smape (toReals r1.val) (toReals r2.val))
          (pred.val.drop i.val) (truth.val.drop i.val)).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s i r hn hs h
  unfold ste.ste_2.ste_loop at h
  unfold loop at h
  obtain ⟨c, hc, h⟩ := bind_raw_ok_inv h
  try simp only at hc
  unfold ste.ste_2.ste_loop.body at hc
  try simp only at hc
  split_ifs at hc with h1 h2
  · have h1' : i.val < pred.val.length := by simpa using h1
    have h2' : i.val < truth.val.length := by simpa using h2
    obtain ⟨v, hv, hc⟩ := bind_ok_inv hc
    obtain ⟨v1, hv1, hc⟩ := bind_ok_inv hc
    obtain ⟨e, he, hc⟩ := bind_ok_inv hc
    obtain ⟨s1, hs1, hc⟩ := bind_ok_inv hc
    obtain ⟨i3, hi3, hc⟩ := bind_ok_inv hc
    simp only [Result.ok.injEq] at hc
    subst hc
    try simp only at h
    have hloop : ste.ste_2.ste_loop pred truth s1 i3 = .ok r := h
    have ei3 : i3.val = i.val + 1 := by rw [uscalar_add_ok hi3]; simp
    obtain ⟨he0, heV⟩ := smape_ok he
    rw [vec_deref_val, vec_deref_val] at heV
    obtain ⟨hs10, hs1V⟩ := add_ok hs1 hs he0
    obtain ⟨hr0, hrV⟩ := ih (pred.val.length - i3.val) (by omega) s1 i3 r rfl hs10 hloop
    refine ⟨hr0, ?_⟩
    obtain ⟨hvl, hvv⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hv)
    obtain ⟨hv1l, hv1v⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hv1)
    rw [ei3] at hrV
    rw [hrV, hs1V, heV, List.drop_eq_getElem_cons hvl, List.drop_eq_getElem_cons hv1l, hvv,
      hv1v]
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

/-! ## 本体 -/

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
  unfold ste.ste_2.ste at hRustReturns
  obtain ⟨v, hv, h⟩ := bind_ok_inv hRustReturns
  obtain ⟨v1, hv1, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  have hne := vec_ne_usize_ok hb
  have hshape : v.val = v1.val ↔
      SteSpec.shape (toArray2 pred) = SteSpec.shape (toArray2 truth) := by
    rw [← shape_ok hv, ← shape_ok hv1]
    constructor
    · intro heq; rw [heq]
    · intro heq
      exact List.map_injective_iff.mpr (fun x y hxy => (UScalar.eq_equiv x y).mpr hxy) heq
  unfold SteSpec.ste
  try simp only at h
  split_ifs at h with hb'
  · simp only [Result.ok.injEq] at h
    subst h
    have hdiff : SteSpec.shape (toArray2 pred) ≠ SteSpec.shape (toArray2 truth) := by
      intro heq
      have := hne.mpr (hshape.mpr heq)
      simp [this] at hb'
    simp [hdiff]
  · have hb0 : b = false := by simpa using hb'
    have hsame := hshape.mp (hne.mp hb0)
    simp only [hsame, ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
    simp only [alloc.vec.Vec.is_empty, Result.ok.injEq] at hb1
    subst hb1
    try simp only at h
    split_ifs at h with hemp
    · simp only [Result.ok.injEq] at h
      subst h
      have hnil : pred.val = [] := by simpa using hemp
      simp [toArray2, hnil]
    · obtain ⟨sum, hsum, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
      simp only [Result.ok.injEq] at h
      subst h
      simp only [lift, Result.ok.injEq] at hi1
      subst hi1
      obtain ⟨hs0, hsV⟩ := ste_loop_ok pred truth _ _ 0#usize sum rfl (by simp) hsum
      have hsV' : ratioVal sum =
          (List.zipWith SteSpec.smape (toArray2 pred) (toArray2 truth)).sum := by
        rw [hsV]; simp [ratioVal, toArray2, toReals, List.zipWith_map]
      have e2 := uscalar_mul_ok hi2
      rw [usize_cast_u128_val, alloc.vec.Vec.len_val] at e2
      show (sum.num.val : ℝ) / (i2.val : ℝ) = _
      rw [e2]
      push_cast
      rw [← div_div]
      unfold ratioVal at hsV'
      rw [hsV']
      all_goals (try simp [toArray2])

#print axioms ste_eq_spec

end SteProof
