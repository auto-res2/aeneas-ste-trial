import BigProof
import Generated.Ask
import AskSpec

open Aeneas Aeneas.Std BigProof

namespace AskProof

def bytes (v : alloc.vec.Vec Std.U8) : List ℕ := v.val.map (·.val)

theorem bytes_push {v w : alloc.vec.Vec Std.U8} {x : Std.U8}
    (h : alloc.vec.Vec.push v x = .ok w) : bytes w = bytes v ++ [x.val] := by
  simp [bytes, vec_push_ok h]

theorem escape_loop_ok (text : alloc.vec.Vec Std.U8) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.U8) (i : Std.Usize) (r : alloc.vec.Vec Std.U8),
      text.val.length - i.val = n → ask.escape_loop text result i = .ok r →
      bytes r = bytes result ++ AskSpec.escape ((text.val.drop i.val).map (·.val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro result i r hn h
  unfold ask.escape_loop at h
  unfold loop at h
  obtain ⟨s, hs, h⟩ := bind_raw_ok_inv h
  simp only at hs
  unfold ask.escape_loop.body at hs
  simp only at hs
  split_ifs at hs with h1
  · have h1' : i.val < text.val.length := by simpa using h1
    obtain ⟨c, hc, hs⟩ := bind_ok_inv hs
    obtain ⟨result1, hr1, hs⟩ := bind_ok_inv hs
    obtain ⟨i2, hi2, hs⟩ := bind_ok_inv hs
    simp only [Result.ok.injEq] at hs
    subst hs
    simp only at h
    have hloop : ask.escape_loop text result1 i2 = .ok r := h
    have ei : i2.val = i.val + 1 := by rw [add_val hi2]; simp
    -- この 1 文字で足したもの
    have hbyte : bytes result1 = bytes result ++ AskSpec.escapeByte c.val := by
      unfold AskSpec.escapeByte
      split_ifs at hr1 with h34 h92 h10
      · obtain ⟨w, hw, hr1⟩ := bind_ok_inv hr1
        rw [bytes_push hr1, bytes_push hw, h34]; simp
      · obtain ⟨w, hw, hr1⟩ := bind_ok_inv hr1
        rw [bytes_push hr1, bytes_push hw, h92]; simp
      · obtain ⟨w, hw, hr1⟩ := bind_ok_inv hr1
        rw [bytes_push hr1, bytes_push hw, h10]; simp
      · have n34 : c.val ≠ 34 := fun e => h34 ((UScalar.eq_equiv c 34#u8).mpr e)
        have n92 : c.val ≠ 92 := fun e => h92 ((UScalar.eq_equiv c 92#u8).mpr e)
        have n10 : c.val ≠ 10 := fun e => h10 ((UScalar.eq_equiv c 10#u8).mpr e)
        rw [bytes_push hr1]; simp [n34, n92, n10]
    obtain ⟨hcl, hcv⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hc)
    rw [ih (text.val.length - i2.val) (by omega) result1 i2 r rfl hloop, hbyte, ei,
      List.drop_eq_getElem_cons hcl, hcv]
    simp [AskSpec.escape]
  · have h1' : text.val.length ≤ i.val := by simpa using h1
    simp only [Result.ok.injEq] at hs
    subst hs
    simp only [Result.ok.injEq] at h
    subst h
    simp [AskSpec.escape, List.drop_eq_nil_of_le h1']

theorem first_line_loop_ok (text : alloc.vec.Vec Std.U8) :
    ∀ (n : ℕ) (result : alloc.vec.Vec Std.U8) (i : Std.Usize) (r : alloc.vec.Vec Std.U8),
      text.val.length - i.val = n → ask.first_line_loop text result i = .ok r →
      bytes r = bytes result ++ AskSpec.firstLine ((text.val.drop i.val).map (·.val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro result i r hn h
  unfold ask.first_line_loop at h
  unfold loop at h
  obtain ⟨s, hs, h⟩ := bind_raw_ok_inv h
  simp only at hs
  unfold ask.first_line_loop.body at hs
  simp only at hs
  split_ifs at hs with h1
  · have h1' : i.val < text.val.length := by simpa using h1
    obtain ⟨c, hc, hs⟩ := bind_ok_inv hs
    obtain ⟨hcl, hcv⟩ := List.getElem?_eq_some_iff.mp (vec_index_ok hc)
    split_ifs at hs with h10
    · simp only [Result.ok.injEq] at hs
      subst hs
      simp only [Result.ok.injEq] at h
      subst h
      rw [List.drop_eq_getElem_cons hcl, hcv, h10]
      simp [AskSpec.firstLine]
    · obtain ⟨result1, hr1, hs⟩ := bind_ok_inv hs
      obtain ⟨i3, hi3, hs⟩ := bind_ok_inv hs
      simp only [Result.ok.injEq] at hs
      subst hs
      simp only at h
      have hloop : ask.first_line_loop text result1 i3 = .ok r := h
      have ei : i3.val = i.val + 1 := by rw [add_val hi3]; simp
      have n10 : c.val ≠ 10 := fun e => h10 ((UScalar.eq_equiv c 10#u8).mpr e)
      rw [ih (text.val.length - i3.val) (by omega) result1 i3 r rfl hloop, bytes_push hr1, ei,
        List.drop_eq_getElem_cons hcl, hcv]
      simp [AskSpec.firstLine, n10]
  · have h1' : text.val.length ≤ i.val := by simpa using h1
    simp only [Result.ok.injEq] at hs
    subst hs
    simp only [Result.ok.injEq] at h
    subst h
    simp [AskSpec.firstLine, List.drop_eq_nil_of_le h1']

-- 外部の API（inst.send）が何を返しても、ask_model は、仕様どおりの内容を送り、返ったものを仕様どおりに処理する
theorem ask_model_eq_spec :
    ∀ {S : Type} (inst : ask.Sender S) (sender : S) (prompt r : alloc.vec.Vec Std.U8),
      ask.ask_model inst sender prompt = .ok r →
        ∃ request response,
          bytes request = AskSpec.escape (bytes prompt) ∧
          inst.send sender request = .ok response ∧
          bytes r = AskSpec.firstLine (bytes response) := by
  intro S inst sender prompt r h
  unfold ask.ask_model at h
  obtain ⟨request, hq, h⟩ := bind_ok_inv h
  obtain ⟨response, hs, h⟩ := bind_ok_inv h
  refine ⟨request, response, ?_, hs, ?_⟩
  · rw [escape_loop_ok prompt _ _ 0#usize request rfl hq]
    simp [bytes]
  · rw [first_line_loop_ok response _ _ 0#usize r rfl h]
    simp [bytes]

#print axioms ask_model_eq_spec

end AskProof
