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

namespace Dyadic

def full (d s : ℕ) : Set ℕ :=
  {n | ∃ a : Machine n, ∀ w, observe a w = shiftedBy d s w}

def positive (d s : ℕ) : Set ℕ :=
  {n | ∃ a : Machine n, ∀ v, legal d 0 (true :: v) = true →
    observe a (true :: v) = shiftedBy d s (true :: v)}

theorem exact_one (d : ℕ) (hd : 2 ≤ d) :
    IsLeast (full d 1) (2 * d - 1) ∧ IsLeast (positive d 1) (2 * d - 1) := by sorry

theorem exact_two (d : ℕ) (hd : 2 ≤ d) :
    IsLeast (full d 2) (3 * d - 2) ∧ IsLeast (positive d 2) (3 * d - 2) := by sorry

end Dyadic
end Multinacci

namespace Multinacci

namespace CanonicalPoint

/-- Only legal, nonempty inputs whose first digit is one constrain the machine. -/
theorem weight_bound (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (n : ℕ) (a : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe a (true :: v) = shiftedBy d (weight d m - 1) (true :: v)) :
    d + (d - 1) * m ≤ n := by sorry

theorem tribonacci_weight_bound (m : ℕ) (hm : 1 ≤ m)
    (n : ℕ) (a : Machine n)
    (ok : ∀ v, legal 3 0 (true :: v) = true →
      observe a (true :: v) = shiftedBy 3 (weight 3 m - 1) (true :: v)) :
    2 * m + 3 ≤ n := by sorry

end CanonicalPoint
end Multinacci
