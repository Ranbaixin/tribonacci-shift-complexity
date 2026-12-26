module
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Card

/-! Partial MSD machines for the d-bonacci word, with positions starting at zero. -/
@[expose] public section
namespace Multinacci

def subst (d x : ℕ) : List ℕ := if x+1 < d then [0,x+1] else [0]

def block (d : ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k+1, x => (subst d x).flatMap (block d k)

def weight (d k : ℕ) := (block d k 0).length

def cut (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cut d k + weight d k

def value (d : ℕ) : List Bool → ℕ
  | [] => 0
  | bit :: w => (if bit then weight d w.length else 0) + value d w

def legal (d : ℕ) : ℕ → List Bool → Bool
  | _, [] => true
  | _, false :: w => legal d 0 w
  | x, true :: w => if x+1 < d then legal d (x+1) w else false

def letterAt (d i : ℕ) := (block d (i+1) 0)[i]?

def shiftedBy (d s : ℕ) (w : List Bool) :=
  if legal d 0 w then letterAt d (value d w + s) else none

structure Machine (n : ℕ) where
  start : Fin n
  step : Fin n → Bool → Option (Fin n)
  output : Fin n → ℕ

def run {n : ℕ} (m : Machine n) : Option (Fin n) → List Bool → Option (Fin n)
  | q, [] => q
  | q, b :: w => run m (q.bind fun p => m.step p b) w

def observe {n : ℕ} (m : Machine n) (w : List Bool) :=
  (run m (some m.start) w).map m.output

end Multinacci

namespace Multinacci

namespace CanonicalPoint

/-- Positive numerals only. The suffix witnessing a state split may be padded. -/
theorem zero_positions (d s j : ℕ) (hd : 2 ≤ d)
    (lo : cut d j < s) (hi : s ≤ cut d (j+1))
    (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d s (true :: v)) :
    ∃ u : List Bool, u.length = j ∧ legal d 0 u = true ∧
      value d u + s = cut d (j+1) ∧ 1 + (d-1)*(u.count false + 1) ≤ n := by sorry

theorem cut_bound (d k : ℕ) (hd : 2 ≤ d) (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d (cut d k) (true :: v)) :
    1 + (d-1)*k ≤ n := by sorry

theorem zero_shift (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d 0 (true :: v)) :
    d ≤ n := by sorry

theorem positive_endpoint (d s k : ℕ) (hd : 2 ≤ d) (hs : cut d k ≤ s)
    (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d s (true :: v)) :
    d + (d-1)*(k+1) ≤ d*n := by sorry

end CanonicalPoint
end Multinacci
