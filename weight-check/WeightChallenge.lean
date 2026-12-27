module

public import Mathlib.Data.Fintype.Card

/-!
Standalone statement for the six successive numeral weights. Input is read
from the most significant digit. The empty word and initial zeros are allowed.
The option type accounts for an implicit sink outside the live state count.
-/

@[expose] public section
namespace Tribonacci

inductive Letter | a | b | c deriving DecidableEq, Repr
open Letter

def subst : Letter → List Letter
  | a => [a,b]
  | b => [a,c]
  | c => [a]

def block : Nat → Letter → List Letter
  | 0, x => [x]
  | k+1, x => (subst x).flatMap (block k)

def weight (k : Nat) : Nat := (block k a).length

def value : List Bool → Nat
  | [] => 0
  | bit :: w => (if bit then weight w.length else 0) + value w

def legal : Letter → List Bool → Bool
  | _, [] => true
  | _, false :: w => legal a w
  | a, true :: w => legal b w
  | b, true :: w => legal c w
  | c, true :: _ => false

def letterAt (n : Nat) : Option Letter := (block (n+1) a)[n]?

structure Machine (n : Nat) where
  start : Fin n
  step : Fin n → Bool → Option (Fin n)
  output : Fin n → Letter

def run {n : Nat} (m : Machine n) : Option (Fin n) → List Bool → Option (Fin n)
  | q, [] => q
  | q, x :: w => run m (q.bind fun s => m.step s x) w

def observe {n : Nat} (m : Machine n) (w : List Bool) : Option Letter :=
  (run m (some m.start) w).map m.output

def shiftedBy (c : Nat) (w : List Bool) : Option Letter :=
  if legal a w then letterAt (value w + c) else none

def Exact (c k : Nat) : Prop :=
  (∃ m : Machine k, ∀ w, observe m w = shiftedBy c w) ∧
  (∀ n (m : Machine n), (∀ w, observe m w = shiftedBy c w) → k ≤ n)

theorem six_additional_shifts :
    Exact 44 44 ∧ Exact 81 65 ∧ Exact 149 90 ∧ Exact 274 106 ∧
    Exact 504 150 ∧ Exact 927 200 := by sorry

end Tribonacci
