module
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

namespace Multinacci.Late

def phase : ℕ → List Bool → ℕ
  | x, [] => x
  | _, false :: p => phase 0 p
  | x, true :: p => phase (x+1) p

theorem cutoff (d s j : ℕ) (hd : 2 ≤ d) (lo : cut d j < s) (hi : s ≤ cut d (j+1)) :
    (∀ p q u : List Bool, legal d 0 p = true → legal d 0 q = true →
      phase 0 p = phase 0 q → j < u.length →
      shiftedBy d s (p++u) = shiftedBy d s (q++u)) ∧
    (∃ p q u : List Bool, legal d 0 p = true ∧ legal d 0 q = true ∧
      phase 0 p = phase 0 q ∧ u.length = j ∧
      shiftedBy d s (p++u) ≠ shiftedBy d s (q++u)) := by sorry

theorem precise (d s : ℕ) (hd : 2 ≤ d) (hs : 0 < s) :
    ∃! j : ℕ, cut d j < s ∧ s ≤ cut d (j+1) ∧
      (∀ p q u : List Bool, legal d 0 p = true → legal d 0 q = true →
        phase 0 p = phase 0 q → j < u.length →
        shiftedBy d s (p++u) = shiftedBy d s (q++u)) ∧
      (∃ p q u : List Bool, legal d 0 p = true ∧ legal d 0 q = true ∧
        phase 0 p = phase 0 q ∧ u.length = j ∧
        legal d 0 (p++u) = true ∧ legal d 0 (q++u) = true ∧
        shiftedBy d s (p++u) ≠ shiftedBy d s (q++u)) := by sorry

end Multinacci.Late
