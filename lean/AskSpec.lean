import Mathlib

-- 外部の API を使う工程の仕様。文字は、バイトの値の並びで表す
namespace AskSpec

-- JSON の文字列の中に置けるように、「"」「\」と改行の前に「\」を付ける
def escapeByte (c : ℕ) : List ℕ :=
  if c = 34 then [92, 34] else if c = 92 then [92, 92] else if c = 10 then [92, 110] else [c]

def escape (text : List ℕ) : List ℕ := text.flatMap escapeByte

-- 最初の改行の前まで
def firstLine (text : List ℕ) : List ℕ := text.takeWhile (fun c => c ≠ 10)

end AskSpec
