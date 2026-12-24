import Mathlib

namespace SteSpec

-- 行：species、列：時刻
abbrev Array2 := List (List ℝ)

def shape (a: Array2) : List ℕ := a.length :: a.map List.length

def size (a : Array2) : ℕ := (a.map List.length).sum

-- 1 species・1 時刻における誤差
noncomputable def elementSmape (predValue truthValue : ℝ) : ℝ :=
  if |predValue| + |truthValue| = 0 then
    0
  else
    |predValue - truthValue| / (|predValue| + |truthValue|)

-- 1 speciesについて全時刻の誤差を平均
noncomputable def smape (predRow truthRow : List ℝ) : ℝ :=
  (List.zipWith elementSmape predRow truthRow).sum / (predRow.length : ℝ) 

-- 全 speciesについてSMAPEを平均
noncomputable def ste (pred truth : Array2) : ℝ :=
  if shape pred ≠ shape truth then 
    1
  else
   (List.zipWith smape pred truth).sum / (pred.length : ℝ)
