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

theorem logarithmic (d s k : ℕ) (hd : 2 ≤ d) (h : 2^k ≤ s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy d s w) : d+(d-1)*(k+1) ≤ n := by sorry

theorem lower (d s k : ℕ) (hd : 2 ≤ d) (h : cut d k < s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy d s w) : d+(d-1)*(k+1) ≤ n := by sorry

theorem fibonacci (s k : ℕ) (h : 2^k ≤ s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy 2 s w) : k+3 ≤ n := by sorry

end Multinacci
