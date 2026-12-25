import Generated.Ste3
import Mathlib

open Aeneas Aeneas.Std

-- ste_3.rs の、大きな整数の関数の補題。どれも「値を返したなら、その値は正しい」の形
namespace BigProof

/-! ## 汎用の補題 -/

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

theorem add_val {ty} {x y z : UScalar ty} (h : (HAdd.hAdd x y : Result (UScalar ty)) = .ok z) :
    z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem mul_val {ty} {x y z : UScalar ty} (h : (HMul.hMul x y : Result (UScalar ty)) = .ok z) :
    z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = x * y from rfl, h, Result.match.ok] at this
  exact this.2.1

theorem sub_val {ty} {x y z : UScalar ty} (h : (HSub.hSub x y : Result (UScalar ty)) = .ok z) :
    x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem div_val {ty} {x y z : UScalar ty} (hy : y.val ≠ 0)
    (h : (HDiv.hDiv x y : Result (UScalar ty)) = .ok z) : z.val = x.val / y.val := by
  obtain ⟨w, hw, e⟩ := UScalar.div_spec x hy
  rw [h] at hw
  simp only [Result.ok.injEq] at hw
  rw [hw]; exact e

theorem rem_val {ty} {x y z : UScalar ty} (hy : y.val ≠ 0)
    (h : (HMod.hMod x y : Result (UScalar ty)) = .ok z) : z.val = x.val % y.val := by
  have := UScalar.rem_spec x hy
  rw [h, WP.spec_ok] at this
  exact this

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

theorem vec_push_ok {α : Type} {v w : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok w) : w.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · simp only [Result.ok.injEq] at h; subst h; simp
  · simp at h

/-! ## 桁の並びが表す数（Rust に依らない） -/

abbrev B : ℕ := 4294967296

-- 下から i 桁までが表す数。並びより上の桁は 0
def low (l : List ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, l.getD j 0 * B ^ j

theorem low_succ (l : List ℕ) (i : ℕ) : low l (i + 1) = low l i + l.getD i 0 * B ^ i :=
  Finset.sum_range_succ _ _

theorem low_zero (l : List ℕ) : low l 0 = 0 := by simp [low]

-- 並びの長さ以上まで足せば、その並びが表す数になる
theorem low_eq : ∀ (l : List ℕ) (i : ℕ), l.length ≤ i → low l i = Nat.ofDigits B l
  | [], i, _ => by simp [low]
  | d :: l, 0, h => by simp at h
  | d :: l, i + 1, h => by
      have ih := low_eq l i (by simpa using h)
      unfold low at ih ⊢
      rw [Finset.sum_range_succ', Nat.ofDigits_cons, ← ih, Finset.mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]; ring

-- 桁を shift だけ上にずらした並びは、B^shift 倍
theorem ofDigits_shift (shift : ℕ) (l : List ℕ) :
    Nat.ofDigits B (List.replicate shift 0 ++ l) = B ^ shift * Nat.ofDigits B l := by
  induction shift with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih, pow_succ]
    ring

theorem getD_shift (shift : ℕ) (l : List ℕ) (i : ℕ) :
    (List.replicate shift 0 ++ l).getD i 0 = if i < shift then 0 else l.getD (i - shift) 0 := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD, h]
  · rw [List.getD_append_right _ _ _ _ (by simpa using h)]
    simp

theorem ofDigits_eq_zero : ∀ l : List ℕ, Nat.ofDigits B l = 0 ↔ ∀ d ∈ l, d = 0
  | [] => by simp
  | d :: l => by
      rw [Nat.ofDigits_cons]
      simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero, List.mem_cons,
        forall_eq_or_imp, ofDigits_eq_zero l]
      simp [B]

/-! ## Rust の大きな整数が表す数 -/

def digits (v : alloc.vec.Vec Std.U32) : List ℕ := v.val.map (·.val)

def big (v : alloc.vec.Vec Std.U32) : ℕ := Nat.ofDigits B (digits v)

theorem digits_length (v : alloc.vec.Vec Std.U32) : (digits v).length = v.val.length := by
  simp [digits]

theorem u32_lt (x : Std.U32) : x.val < B := by
  have := x.hBounds
  simpa [B] using this

theorem u64_lt (x : Std.U64) : x.val < B * B := by
  have := x.hBounds
  simpa [B] using this

theorem big_lt (v : alloc.vec.Vec Std.U32) : big v < B ^ v.val.length := by
  rw [← digits_length]
  apply Nat.ofDigits_lt_base_pow_length (by norm_num [B])
  intro d hd
  simp only [digits, List.mem_map] at hd
  obtain ⟨x, _, rfl⟩ := hd
  exact u32_lt x

theorem digits_new : digits (alloc.vec.Vec.new Std.U32) = [] := by simp [digits]

theorem big_new : big (alloc.vec.Vec.new Std.U32) = 0 := by simp [big, digits_new]

theorem big_push {v w : alloc.vec.Vec Std.U32} {x : Std.U32}
    (h : alloc.vec.Vec.push v x = .ok w) :
    big w = big v + B ^ v.val.length * x.val ∧ w.val.length = v.val.length + 1 := by
  have e := vec_push_ok h
  refine ⟨?_, by rw [e]; simp⟩
  unfold big
  rw [show digits w = digits v ++ [x.val] by simp [digits, e], Nat.ofDigits_append,
    Nat.ofDigits_singleton, digits_length]

theorem base_val : (ste.ste_3.BASE).val = B := by
  unfold ste.ste_3.BASE; rfl

theorem base_ne : (ste.ste_3.BASE).val ≠ 0 := by rw [base_val]; norm_num [B]

theorem cast_u32_val {x : Std.U64} (h : x.val < B) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa [B] using h)

theorem cast_u64_val (x : Std.U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := u32_lt x
  simp only [UScalarTy.U64_numBits_eq, B] at *
  omega

/-! ## 関数ごとの補題 -/

theorem digit_ok {a : alloc.vec.Vec Std.U32} {i : Std.Usize} {d : Std.U64}
    (h : ste.ste_3.digit a i = .ok d) : d.val = (digits a).getD i.val 0 ∧ d.val < B := by
  unfold ste.ste_3.digit at h
  simp only at h
  split_ifs at h with hi
  · obtain ⟨x, hx, h⟩ := bind_ok_inv h
    simp only [Result.ok.injEq] at h
    subst h
    rw [cast_u64_val]
    refine ⟨?_, u32_lt x⟩
    simp [digits, List.getD, vec_index_ok hx]
  · simp only [Result.ok.injEq] at h
    subst h
    have hi' : a.val.length ≤ i.val := by simpa using hi
    refine ⟨?_, by norm_num [B]⟩
    rw [List.getD_eq_default _ _ (by rw [digits_length]; exact hi')]
    rfl

theorem longer_ok {a b c : Std.Usize} (h : ste.ste_3.longer a b = .ok c) :
    a.val ≤ c.val ∧ b.val ≤ c.val := by
  unfold ste.ste_3.longer at h
  split_ifs at h with hab
  · simp only [Result.ok.injEq] at h
    subst h
    have : a.val < b.val := by simpa using hab
    omega
  · simp only [Result.ok.injEq] at h
    subst h
    have : ¬ a.val < b.val := by simpa using hab
    omega

theorem from_u64_ok {x : Std.U64} {r : alloc.vec.Vec Std.U32}
    (h : ste.ste_3.from_u64 x = .ok r) : big r = x.val := by
  unfold ste.ste_3.from_u64 at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨v, hv, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  simp only [lift, Result.ok.injEq] at hi1 hi3
  subst hi1 hi3
  have ei := rem_val base_ne hi
  have ei2 := div_val base_ne hi2
  rw [base_val] at ei ei2
  have hx := u64_lt x
  obtain ⟨e1, l1⟩ := big_push hv
  obtain ⟨e2, _⟩ := big_push h
  rw [e2, e1, l1, big_new, cast_u32_val (by rw [ei]; exact Nat.mod_lt _ (by norm_num [B])),
    cast_u32_val (by rw [ei2]; exact Nat.div_lt_of_lt_mul hx), ei, ei2]
  rw [show (alloc.vec.Vec.new Std.U32).val.length = 0 by simp]
  simp only [zero_add, pow_zero, one_mul, pow_one]
  exact Nat.mod_add_div x.val B

theorem is_zero_loop_ok (a : alloc.vec.Vec Std.U32) :
    ∀ (n : ℕ) (zero : Bool) (i : Std.Usize) (r : Bool),
      a.val.length - i.val = n → ste.ste_3.is_zero_loop a zero i = .ok r →
      (r = true ↔ zero = true ∧ ∀ x ∈ a.val.drop i.val, x.val = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro zero i r hn h
  unfold ste.ste_3.is_zero_loop at h
  unfold loop at h
  obtain ⟨c, hc, h⟩ := bind_raw_ok_inv h
  simp only at hc
  unfold ste.ste_3.is_zero_loop.body at hc
  simp only at hc
  split_ifs at hc with h1
  · have h1' : i.val < a.val.length := by simpa using h1
    obtain ⟨x, hx, hc⟩ := bind_ok_inv hc
    obtain ⟨zero1, hz, hc⟩ := bind_ok_inv hc
    obtain ⟨i3, hi3, hc⟩ := bind_ok_inv hc
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only at h
    have hloop : ste.ste_3.is_zero_loop a zero1 i3 = .ok r := h
    have ei : i3.val = i.val + 1 := by rw [add_val hi3]; simp
    have hr := ih (a.val.length - i3.val) (by omega) zero1 i3 r rfl hloop
    obtain ⟨hxl, hxv⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hx)
    have hz' : zero1 = true ↔ zero = true ∧ x.val = 0 := by
      split_ifs at hz with h2
      · simp only [Result.ok.injEq] at hz
        subst hz
        have hne : x ≠ 0#u32 := by simpa using h2
        have : x.val ≠ 0 := by
          intro h0; exact hne ((UScalar.eq_equiv x 0#u32).mpr (by simpa using h0))
        simp [this]
      · simp only [Result.ok.injEq] at hz
        subst hz
        have heq : x = 0#u32 := (UScalar.eq_equiv x 0#u32).mpr (by simpa using h2)
        simp [heq]
    rw [hr, hz', ei, List.drop_eq_getElem_cons hxl, hxv]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto
  · have h1' : a.val.length ≤ i.val := by simpa using h1
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only [Result.ok.injEq] at h
    subst h
    simp [List.drop_eq_nil_of_le h1']

theorem is_zero_ok {a : alloc.vec.Vec Std.U32} {r : Bool}
    (h : ste.ste_3.is_zero a = .ok r) : r = true ↔ big a = 0 := by
  rw [is_zero_loop_ok a _ true 0#usize r rfl h]
  unfold big
  rw [ofDigits_eq_zero]
  simp [digits]

theorem shifted_digit_ok {b : alloc.vec.Vec Std.U32} {shift i : Std.Usize} {d : Std.U64}
    (h : ste.ste_3.shifted_digit b shift i = .ok d) :
    d.val = (List.replicate shift.val 0 ++ digits b).getD i.val 0 := by
  unfold ste.ste_3.shifted_digit at h
  rw [getD_shift]
  split_ifs at h with hi
  · simp only [Result.ok.injEq] at h
    subst h
    have : i.val < shift.val := by simpa using hi
    simp [this]
  · obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    have hlt : ¬ i.val < shift.val := by simpa using hi
    have e := sub_val hi1
    rw [(digit_ok h).1, ite_eq_right hlt]
    congr 1
    omega

-- add_mul のループ: i 桁目まで足した和は、出した桁と、繰り上がりで表される
theorem add_mul_loop_ok (a b : alloc.vec.Vec Std.U32) (m : Std.U32) (shift length : Std.Usize) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.U32) (carry : Std.U64) (i : Std.Usize)
      (r : alloc.vec.Vec Std.U32) (c : Std.U64),
      length.val - i.val = n → i.val ≤ length.val → result.val.length = i.val → carry.val < B →
      big result + carry.val * B ^ i.val =
        low (digits a) i.val + low (List.replicate shift.val 0 ++ digits b) i.val * m.val →
      ste.ste_3.add_mul_loop a b m shift result carry length i = .ok (r, c) →
      r.val.length = length.val ∧ c.val < B ∧ big r + c.val * B ^ length.val =
        low (digits a) length.val
          + low (List.replicate shift.val 0 ++ digits b) length.val * m.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro result carry i r c hn hle hlen hcarry hinv h
  unfold ste.ste_3.add_mul_loop at h
  unfold loop at h
  obtain ⟨s, hs, h⟩ := bind_raw_ok_inv h
  simp only at hs
  unfold ste.ste_3.add_mul_loop.body at hs
  split_ifs at hs with h1
  · have h1' : i.val < length.val := by simpa using h1
    obtain ⟨i1, hi1, hs⟩ := bind_ok_inv hs
    obtain ⟨i2, hi2, hs⟩ := bind_ok_inv hs
    obtain ⟨i3, hi3, hs⟩ := bind_ok_inv hs
    obtain ⟨i4, hi4, hs⟩ := bind_ok_inv hs
    obtain ⟨i5, hi5, hs⟩ := bind_ok_inv hs
    obtain ⟨total, htotal, hs⟩ := bind_ok_inv hs
    obtain ⟨i6, hi6, hs⟩ := bind_ok_inv hs
    obtain ⟨i7, hi7, hs⟩ := bind_ok_inv hs
    obtain ⟨result1, hr1, hs⟩ := bind_ok_inv hs
    obtain ⟨carry1, hc1, hs⟩ := bind_ok_inv hs
    obtain ⟨i8, hi8, hs⟩ := bind_ok_inv hs
    simp only [Result.ok.injEq] at hs
    subst hs
    simp only at h
    have hloop : ste.ste_3.add_mul_loop a b m shift result1 carry1 length i8 = .ok (r, c) := h
    simp only [lift, Result.ok.injEq] at hi3 hi7
    subst hi3 hi7
    have e1 := (digit_ok hi1).1
    have e2 := shifted_digit_ok hi2
    have e4 := mul_val hi4
    rw [cast_u64_val] at e4
    have e5 := add_val hi5
    have et := add_val htotal
    have e6 := rem_val base_ne hi6
    have ec := div_val base_ne hc1
    rw [base_val] at e6 ec
    have e8 : i8.val = i.val + 1 := by rw [add_val hi8]; simp
    obtain ⟨er, el⟩ := big_push hr1
    rw [cast_u32_val (by rw [e6]; exact Nat.mod_lt _ (by norm_num [B])), hlen] at er
    have hsplit := Nat.mod_add_div total.val B
    refine ih (length.val - i8.val) (by omega) result1 carry1 i8 r c rfl (by omega)
      (by omega) (by rw [ec]; exact Nat.div_lt_of_lt_mul (u64_lt total)) ?_ hloop
    rw [e8, low_succ, low_succ, er, ← e1, ← e2, e6, ec, pow_succ]
    calc big result + B ^ i.val * (total.val % B) + total.val / B * (B ^ i.val * B)
        = big result + B ^ i.val * (total.val % B + B * (total.val / B)) := by ring
      _ = big result + B ^ i.val * total.val := by rw [hsplit]
      _ = (big result + carry.val * B ^ i.val) + B ^ i.val * (i1.val + i2.val * m.val) := by
          rw [et, e5, e4]; ring
      _ = _ := by rw [hinv]; ring
  · have h1' : ¬ i.val < length.val := by simpa using h1
    have heq : i.val = length.val := by omega
    simp only [Result.ok.injEq] at hs
    subst hs
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [← heq]
    exact ⟨hlen, hcarry, hinv⟩

theorem add_mul_ok {a b r : alloc.vec.Vec Std.U32} {m : Std.U32} {shift : Std.Usize}
    (h : ste.ste_3.add_mul a b m shift = .ok r) :
    big r = big a + big b * m.val * B ^ shift.val := by
  unfold ste.ste_3.add_mul at h
  simp only at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨length, hl, h⟩ := bind_ok_inv h
  obtain ⟨⟨result, carry⟩, hloop, h⟩ := bind_ok_inv h
  replace h : (if carry != 0#u64 then
      (lift (UScalar.cast .U32 carry) >>= fun x => alloc.vec.Vec.push result x)
      else .ok result) = .ok r := h
  obtain ⟨hla, hlb⟩ := longer_ok hl
  have e2 := add_val hi2
  simp only [alloc.vec.Vec.len_val] at hla e2
  obtain ⟨hlen, hc, hinv⟩ := add_mul_loop_ok a b m shift length _ _ _ 0#usize result carry rfl
    (by simp) (by simp) (by norm_num [B]) (by simp [big_new, low_zero]) hloop
  rw [low_eq _ _ (by rw [digits_length]; exact hla),
    low_eq _ _ (by rw [List.length_append, List.length_replicate, digits_length]; rw [e2] at hlb; exact hlb),
    ofDigits_shift] at hinv
  have hsum : big result + carry.val * B ^ length.val
      = big a + big b * m.val * B ^ shift.val := by
    rw [hinv]; unfold big; ring
  split_ifs at h with h0
  · obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    simp only [lift, Result.ok.injEq] at hi3
    subst hi3
    rw [(big_push h).1, hlen, cast_u32_val hc, ← hsum]
    ring
  · simp only [Result.ok.injEq] at h
    subst h
    have : carry = 0#u64 := (UScalar.eq_equiv carry 0#u64).mpr (by simpa using h0)
    rw [← hsum, this]
    simp

theorem add_ok {a b r : alloc.vec.Vec Std.U32} (h : ste.ste_3.add a b = .ok r) :
    big r = big a + big b := by
  unfold ste.ste_3.add at h
  rw [add_mul_ok h]
  simp

theorem mul_loop_ok (a b : alloc.vec.Vec Std.U32) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.U32) (i : Std.Usize) (r : alloc.vec.Vec Std.U32),
      b.val.length - i.val = n → big result = big a * low (digits b) i.val →
      ste.ste_3.mul_loop a b result i = .ok r → big r = big a * big b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro result i r hn hinv h
  unfold ste.ste_3.mul_loop at h
  unfold loop at h
  obtain ⟨c, hc, h⟩ := bind_raw_ok_inv h
  simp only at hc
  unfold ste.ste_3.mul_loop.body at hc
  simp only at hc
  split_ifs at hc with h1
  · have h1' : i.val < b.val.length := by simpa using h1
    obtain ⟨x, hx, hc⟩ := bind_ok_inv hc
    obtain ⟨result1, hr1, hc⟩ := bind_ok_inv hc
    obtain ⟨i3, hi3, hc⟩ := bind_ok_inv hc
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only at h
    have hloop : ste.ste_3.mul_loop a b result1 i3 = .ok r := h
    have ei : i3.val = i.val + 1 := by rw [add_val hi3]; simp
    refine ih (b.val.length - i3.val) (by omega) result1 i3 r rfl ?_ hloop
    have ex : (digits b).getD i.val 0 = x.val := by
      simp [digits, List.getD, vec_index_ok hx]
    rw [add_mul_ok hr1, hinv, ei, low_succ, ex]
    ring
  · have h1' : b.val.length ≤ i.val := by simpa using h1
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only [Result.ok.injEq] at h
    subst h
    rw [hinv, low_eq _ _ (by rw [digits_length]; exact h1')]
    rfl

theorem mul_ok {a b r : alloc.vec.Vec Std.U32} (h : ste.ste_3.mul a b = .ok r) :
    big r = big a * big b :=
  mul_loop_ok a b _ _ 0#usize r rfl (by simp [big_new, low_zero]) h

-- sub のループ: i 桁目までの差は、出した桁と、借りで表される
theorem sub_loop_ok (a b : alloc.vec.Vec Std.U32) (length : Std.Usize) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.U32) (borrow : Std.U64) (i : Std.Usize)
      (r : alloc.vec.Vec Std.U32) (c : Std.U64),
      length.val - i.val = n → i.val ≤ length.val → result.val.length = i.val → borrow.val ≤ 1 →
      low (digits a) i.val + borrow.val * B ^ i.val = big result + low (digits b) i.val →
      ste.ste_3.sub_loop a b result borrow length i = .ok (r, c) →
      r.val.length = length.val ∧ c.val ≤ 1 ∧
        low (digits a) length.val + c.val * B ^ length.val
          = big r + low (digits b) length.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro result borrow i r c hn hle hlen hborrow hinv h
  unfold ste.ste_3.sub_loop at h
  unfold loop at h
  obtain ⟨s, hs, h⟩ := bind_raw_ok_inv h
  simp only at hs
  unfold ste.ste_3.sub_loop.body at hs
  split_ifs at hs with h1
  · have h1' : i.val < length.val := by simpa using h1
    obtain ⟨i1, hi1, hs⟩ := bind_ok_inv hs
    obtain ⟨i2, hi2, hs⟩ := bind_ok_inv hs
    obtain ⟨i3, hi3, hs⟩ := bind_ok_inv hs
    obtain ⟨i4, hi4, hs⟩ := bind_ok_inv hs
    obtain ⟨total, htotal, hs⟩ := bind_ok_inv hs
    obtain ⟨i5, hi5, hs⟩ := bind_ok_inv hs
    obtain ⟨i6, hi6, hs⟩ := bind_ok_inv hs
    obtain ⟨result1, hr1, hs⟩ := bind_ok_inv hs
    obtain ⟨borrow1, hb1, hs⟩ := bind_ok_inv hs
    obtain ⟨i7, hi7, hs⟩ := bind_ok_inv hs
    simp only [Result.ok.injEq] at hs
    subst hs
    simp only at h
    have hloop : ste.ste_3.sub_loop a b result1 borrow1 length i7 = .ok (r, c) := h
    simp only [lift, Result.ok.injEq] at hi6
    subst hi6
    obtain ⟨e1, l1⟩ := digit_ok hi1
    obtain ⟨e3, _⟩ := digit_ok hi3
    have e2 := add_val hi2
    have e4 := sub_val hi4
    have et := sub_val htotal
    have e5 := rem_val base_ne hi5
    rw [base_val] at e2 e5
    have e7 : i7.val = i.val + 1 := by rw [add_val hi7]; simp
    obtain ⟨er, el⟩ := big_push hr1
    rw [cast_u32_val (by rw [e5]; exact Nat.mod_lt _ (by norm_num [B])), hlen] at er
    -- この桁: a の桁 + B × 次の借り = 出した桁 + b の桁 + 今の借り
    have hdigit : borrow1.val ≤ 1 ∧
        i1.val + B * borrow1.val = total.val % B + i3.val + borrow.val := by
      split_ifs at hb1 with h2
      · simp only [Result.ok.injEq] at hb1
        subst hb1
        have h2' : total.val < B := by
          have := (UScalar.lt_equiv total ste.ste_3.BASE).mp h2
          rwa [base_val] at this
        rw [Nat.mod_eq_of_lt h2']
        simp only [B] at *
        constructor
        · simp
        · simp; omega
      · simp only [Result.ok.injEq] at hb1
        subst hb1
        have h2' : ¬ total.val < B := by
          intro hlt; apply h2
          apply (UScalar.lt_equiv total ste.ste_3.BASE).mpr
          rwa [base_val]
        simp only [B] at *
        constructor
        · simp
        · simp; omega
    refine ih (length.val - i7.val) (by omega) result1 borrow1 i7 r c rfl (by omega)
      (by omega) hdigit.1 ?_ hloop
    rw [e7, low_succ, low_succ, er, ← e1, ← e3, e5, pow_succ]
    calc low (digits a) i.val + i1.val * B ^ i.val + borrow1.val * (B ^ i.val * B)
        = low (digits a) i.val + (i1.val + B * borrow1.val) * B ^ i.val := by ring
      _ = (low (digits a) i.val + borrow.val * B ^ i.val)
            + (total.val % B + i3.val) * B ^ i.val := by rw [hdigit.2]; ring
      _ = _ := by rw [hinv]; ring
  · have h1' : ¬ i.val < length.val := by simpa using h1
    have heq : i.val = length.val := by omega
    simp only [Result.ok.injEq] at hs
    subst hs
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [← heq]
    exact ⟨hlen, hborrow, hinv⟩

-- sub は、足りれば差を返し、足りなければ short を立てる
theorem sub_ok {a b r : alloc.vec.Vec Std.U32} {short : Bool}
    (h : ste.ste_3.sub a b = .ok (r, short)) :
    (short = false ∧ big a = big r + big b) ∨ (short = true ∧ big a < big b) := by
  unfold ste.ste_3.sub at h
  simp only at h
  obtain ⟨length, hl, h⟩ := bind_ok_inv h
  obtain ⟨⟨result, borrow⟩, hloop, h⟩ := bind_ok_inv h
  replace h : Result.ok (result, decide (borrow = 1#u64)) = .ok (r, short) := h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hla, hlb⟩ := longer_ok hl
  simp only [alloc.vec.Vec.len_val] at hla hlb
  obtain ⟨hlen, hc, hinv⟩ := sub_loop_ok a b length _ _ _ 0#usize result borrow rfl
    (by simp) (by simp) (by simp) (by simp [big_new, low_zero]) hloop
  rw [low_eq _ _ (by rw [digits_length]; exact hla),
    low_eq _ _ (by rw [digits_length]; exact hlb)] at hinv
  change big a + borrow.val * B ^ length.val = big result + big b at hinv
  have hbound := big_lt result
  rw [hlen] at hbound
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · left
    rw [h0] at hinv
    refine ⟨?_, by omega⟩
    simp only [decide_eq_false_iff_not]
    intro heq; rw [heq] at h0; simp at h0
  · right
    rw [h1] at hinv
    refine ⟨?_, by omega⟩
    simp only [decide_eq_true_eq]
    exact (UScalar.eq_equiv borrow 1#u64).mpr (by simpa using h1)

theorem abs_diff_ok {a b r : alloc.vec.Vec Std.U32} (h : ste.ste_3.abs_diff a b = .ok r) :
    (big r : ℤ) = |(big a : ℤ) - (big b : ℤ)| := by
  unfold ste.ste_3.abs_diff at h
  obtain ⟨⟨result, short⟩, hsub, h⟩ := bind_ok_inv h
  replace h : (if short then (ste.ste_3.sub b a >>= fun p => .ok p.1) else .ok result)
      = .ok r := h
  rcases sub_ok hsub with ⟨rfl, e⟩ | ⟨rfl, hlt⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    subst h
    rw [abs_of_nonneg (by omega)]; omega
  · simp only [↓reduceIte] at h
    obtain ⟨⟨result1, short1⟩, hsub1, h⟩ := bind_ok_inv h
    simp only [Result.ok.injEq] at h
    subst h
    rcases sub_ok hsub1 with ⟨_, e⟩ | ⟨_, hlt'⟩
    · rw [abs_of_neg (by omega)]; omega
    · omega

theorem double_loop_ok (times : Std.U64) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.U32) (i : Std.U64) (r : alloc.vec.Vec Std.U32),
      times.val - i.val = n → ste.ste_3.double_loop times result i = .ok r →
      big r = big result * 2 ^ (times.val - i.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro result i r hn h
  unfold ste.ste_3.double_loop at h
  unfold loop at h
  obtain ⟨c, hc, h⟩ := bind_raw_ok_inv h
  simp only at hc
  unfold ste.ste_3.double_loop.body at hc
  split_ifs at hc with h1
  · have h1' : i.val < times.val := by simpa using h1
    obtain ⟨result1, hr1, hc⟩ := bind_ok_inv hc
    obtain ⟨i1, hi1, hc⟩ := bind_ok_inv hc
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only at h
    have hloop : ste.ste_3.double_loop times result1 i1 = .ok r := h
    have ei : i1.val = i.val + 1 := by rw [add_val hi1]; simp
    rw [ih (times.val - i1.val) (by omega) result1 i1 r rfl hloop, add_ok hr1,
      show times.val - i.val = (times.val - i1.val) + 1 by omega, pow_succ]
    ring
  · have h1' : ¬ i.val < times.val := by simpa using h1
    simp only [Result.ok.injEq] at hc
    subst hc
    simp only [Result.ok.injEq] at h
    subst h
    rw [show times.val - i.val = 0 by omega]
    simp

theorem double_ok {a r : alloc.vec.Vec Std.U32} {times : Std.U64}
    (h : ste.ste_3.double a times = .ok r) : big r = big a * 2 ^ times.val := by
  have := double_loop_ok times _ a 0#u64 r rfl h
  simpa using this

#print axioms from_u64_ok
#print axioms is_zero_ok
#print axioms mul_ok
#print axioms abs_diff_ok
#print axioms double_ok

end BigProof
