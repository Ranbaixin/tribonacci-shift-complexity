module
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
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

namespace CanonicalPoint

def lastOnes (a : ℕ) : List Bool → ℕ
  | [] => a
  | false :: p => lastOnes 0 p
  | true :: p => lastOnes (a+1) p

def safeProbe (d : ℕ) (w : List Bool) := ∀ a, legal d a w = true

end CanonicalPoint
namespace Probes
open CanonicalPoint

def Domain (d : ℕ) (positive : Bool) (p : List Bool) : Prop :=
  legal d 0 p = true ∧ (positive = true → ∃ v, p = true :: v)

def Probe (d s : ℕ) (positive : Bool) (w : List Bool) : Prop :=
  (∀ p, Domain d positive p → legal d 0 (p ++ w) = true) ∧
  ∀ p q, Domain d positive p → Domain d positive q →
    shiftedBy d s (p ++ w) = shiftedBy d s (q ++ w) → lastOnes 0 p = lastOnes 0 q

theorem one_probe (d s : ℕ) (hd : 2 ≤ d) (pos : Bool) (w : List Bool) :
    Probe d s pos w ↔ safeProbe d w ∧
      (value d w + s = cut d w.length ∨
        (d-1 ≤ w.length ∧ value d w + s = cut d w.length + 2^(d-2))) := by sorry

theorem unique_small (d s : ℕ) (hd : 2 ≤ d) (hs : s < 2^(d-1)) (pos : Bool) :
    ∃! w, Probe d s pos w := by sorry

theorem exactly_two (d s : ℕ) (hd : 2 ≤ d) (hs : 2^(d-1) ≤ s) (pos : Bool) :
    ∃ u v : List Bool, u ≠ v ∧
      value d u + s = cut d u.length ∧
      value d v + s = cut d v.length + 2^(d-2) ∧
      v.length ≤ u.length ∧ u.length ≤ v.length + 1 ∧
      (u.length = v.length + 1 ↔ cut d v.length < s) ∧
      ∀ w, Probe d s pos w ↔ w=u ∨ w=v := by sorry

theorem width (d s l : ℕ) (hd : 2 ≤ d) (pos : Bool) :
    (∃ w : List Bool, Probe d s pos w ∧ w.length ≤ l) ↔
      (if s < 2^(d-1) then s else s-2^(d-2)) ≤ cut d l := by sorry

end Probes
end Multinacci
