import Moments.Theorem1
import Moments.Examples
import Moments.Explicit
/-!
# Sanity checks by evaluation (`decide`)

They test that the definitions mean what the paper says on small cases.
-/

namespace Moments

/-- `wmass` gives a single word of length 3 with two ones its Bernoulli weight `a·c·a`. -/
example : wmass 2 3 3 (fun x => if x = ofString "101" then 1 else 0) = 2 * 3 * 2 := by decide

/-- ... and the whole space the mass `(a+c)^n`. -/
example : wmass 2 3 5 (fun _ => 1) = 5 ^ 5 := by decide

/-- `weight` and `aweight` on explicit words: one factor per letter. -/
example : weight 2 3 (ofString "10110") = 2 * 3 * 2 * 2 * 3 := by decide
example : aweight (fun e : Fin 3 => e.val + 5) (fun i : Fin 4 => if i.val = 1 then (2 : Fin 3) else 0) = 5 * 7 * 5 * 5 := by
  decide

/-- The four words of length 2 have total weight `(2+3)^2`. -/
example : weight 2 3 (ofString "00") + weight 2 3 (ofString "01") + weight 2 3 (ofString "10")
    + weight 2 3 (ofString "11") = 5 ^ 2 := by decide

/-- The cyclic product vanishes for the length-11 pair on page 1 of the paper. -/
example : ∀ t, t < 12 → fold 12 3 (conv (hDiff (ofString "00100111001") (ofString "00110110001"))
    (gDiff (ofString "00100111001") (ofString "00110110001"))) t = 0 := by decide

/-- ... but not for a pair with different moments. -/
example : ¬ ∀ t, t < 12 → fold 12 3 (conv (hDiff (ofString "00100111001") (ofString "00110100101"))
    (gDiff (ofString "00100111001") (ofString "00110100101"))) t = 0 := by decide

/-- `amass` over the alphabet `Fin 3` with weights `1, 2, 3`: total mass `6^3`, and the event
"first letter is `2`" has mass `3 · 6^2`. -/
example : amass (fun e : Fin 3 => e.val + 1) 3 (fun _ => 1) = 6 ^ 3 := by decide
example : amass (fun e : Fin 3 => e.val + 1) 3 (fun x => if x ⟨0, by decide⟩ = 2 then 1 else 0) = 3 * 6 ^ 2 := by
  decide

end Moments
