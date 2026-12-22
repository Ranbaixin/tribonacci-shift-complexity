module

public import Mathlib.Data.Fintype.Card

/-! The Tribonacci word is the fixed point starting at a of a ↦ ab, b ↦ ac, c ↦ a.
The length of the k-th iterate on a is the digit weight at position k from the right. -/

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

/-- Track the run of trailing ones (a=0, b=1, c=2). A third one is invalid. -/
def legal : Letter → List Bool → Bool
  | _, [] => true
  | _, false :: w => legal a w
  | a, true :: w => legal b w
  | b, true :: w => legal c w
  | c, true :: _ => false

/-- All iterates on a are prefixes of the fixed point. Depth n+1 contains position n. -/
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

/-- States exclude the undefined sink. Correctness includes all padded and invalid words. -/
def Exact (c k : Nat) : Prop :=
  (∃ m : Machine k, ∀ w, observe m w = shiftedBy c w) ∧
  (∀ n (m : Machine n), (∀ w, observe m w = shiftedBy c w) → k ≤ n)

structure Complete (S : Type) where
  start : S
  step : S → Bool → S
  output : S → Option Letter

def Complete.read {S : Type} (m : Complete S) (w : List Bool) : Option Letter :=
  m.output (w.foldl m.step m.start)

def ExactTotal (s n : Nat) : Prop :=
  (∃ (S : Type) (_ : Fintype S) (m : Complete S), Fintype.card S = n ∧
    ∀ w, m.read w = shiftedBy s w) ∧
  (∀ (S : Type) [Fintype S] (m : Complete S), (∀ w, m.read w = shiftedBy s w) →
    n ≤ Fintype.card S)

theorem Exact.complete {s n} (h : Exact s n) : ExactTotal s (n + 1) := by sorry
theorem six_total : ExactTotal 33 38 ∧ ExactTotal 34 45 ∧ ExactTotal 43 56 ∧
    ExactTotal 45 56 ∧ ExactTotal 80 79 ∧ ExactTotal 82 61 := by sorry
end Tribonacci
