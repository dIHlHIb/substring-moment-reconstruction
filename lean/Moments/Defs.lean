import Moments.Sums
/-!
# The objects of the paper

Positions of a word of length `n` are numbered `0, …, n-1` here (the paper numbers them
`1, …, n`). A window of length `k` starts at a position `i` with `i + k ≤ n`; there are
`n + 1 - k` of them. Windows carry no location label in the data: only the two sums
`A_k`, `B_k` (or, for the full data, the number of windows of each length and weight).
-/

namespace Moments

/-- A binary word of length `n`. -/
abbrev Word (n : Nat) := Fin n → Bool

/-- The bit at position `j` as an integer (`1` for `true`), and `0` outside the word. -/
def bit {n : Nat} (x : Word n) (j : Nat) : Int :=
  if h : j < n then (if x ⟨j, h⟩ then 1 else 0) else 0

/-- Reversal `x^R`: position `i` of `x^R` holds position `n-1-i` of `x`. -/
def rev {n : Nat} (x : Word n) : Word n := fun i => x ⟨n - 1 - i.val, by omega⟩

/-- `win f i k = f i + f (i+1) + ⋯ + f (i+k-1)`: the window of length `k` starting at `i`.
For `f = bit x` this is the number of ones `w_{i,k}(x)` of that window. -/
def win (f : Nat → Int) (i k : Nat) : Int := sumTo (fun j => f (i + j)) k

/-- `A_k(x)`: the sum, over all `n + 1 - k` windows of length `k`, of their numbers of ones. -/
def momA {n : Nat} (x : Word n) (k : Nat) : Int :=
  sumTo (fun i => win (bit x) i k) (n + 1 - k)

/-- `B_k(x)`: the sum, over all `n + 1 - k` windows of length `k`, of the squares of their
numbers of ones. -/
def momB {n : Nat} (x : Word n) (k : Nat) : Int :=
  sumTo (fun i => win (bit x) i k * win (bit x) i k) (n + 1 - k)

/-- `x` and `y` have the same recorded numbers `A_k, B_k` for every `1 ≤ k ≤ n`. -/
def SameMoments {n : Nat} (x y : Word n) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → momA x k = momA y k ∧ momB x k = momB y k

/-- The number of windows of length `k` of `x` with exactly `w` ones. -/
def windowCount {n : Nat} (x : Word n) (k : Nat) (w : Int) : Int :=
  sumTo (fun i => if win (bit x) i k = w then 1 else 0) (n + 1 - k)

/-- `x` and `y` have the same full data: the same multiset of compositions of all
substrings (equivalently, for every length, the same number of windows of each weight). -/
def SameFull {n : Nat} (x y : Word n) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → ∀ w : Int, windowCount x k w = windowCount y k w

/-- Some word outside `{x, x^R}` has the same two moments at every length. -/
def AmbiguousMoments {n : Nat} (x : Word n) : Prop :=
  ∃ y : Word n, SameMoments x y ∧ y ≠ x ∧ y ≠ rev x

/-- Some word outside `{x, x^R}` has the same full composition data. -/
def AmbiguousFull {n : Nat} (x : Word n) : Prop :=
  ∃ y : Word n, SameFull x y ∧ y ≠ x ∧ y ≠ rev x

end Moments
