module
public import Mathlib.Data.Finset.Card

/-! Equality tests at a common set of word positions. -/
@[expose] public section
namespace DiscreteTheory.Rows
universe u
variable {α : Type u}

def copyAt (X Y : Int → α) (n f : Int) : Prop :=
  ∀ j : Int, 0 ≤ j → j < n → X j = Y (f+j)

def manyCopies (X Y : Int → α) (n D K : Nat) : Prop :=
  ∃ I : Finset Nat, K ≤ I.card ∧
    ∀ start ∈ I, start ≤ D ∧ copyAt X Y (n : Int) (start : Int)

def reads (X Y : Int → α) (n f : Nat) (S : Int → Prop) : Prop :=
  ∀ j : Int, 0 ≤ j → j < n → S j → X j = Y (↑f+j)

def reliable (α : Type u) (n D K : Nat) (S : Int → Prop) : Prop :=
  ∀ (X Y : Int → α) (start : Nat), start ≤ D → manyCopies X Y n D K →
    reads X Y n start S → copyAt X Y n start

def coversEnds (n B : Nat) (S : Int → Prop) : Prop :=
  ∀ j : Int, 0 ≤ j → j < n → j < B ∨ ↑n-(B:Int) ≤ j → S j

def coversAll (n : Nat) (S : Int → Prop) : Prop :=
  ∀ j : Int, 0 ≤ j → j < n → S j

theorem optimal_mask (α : Type u) (diff : ∃ x y : α, x ≠ y)
    (n D K : Nat) (two : 2 ≤ K) (S : Int → Prop) :
    reliable α n D K S ↔ coversEnds n (D+1-K) S := by sorry

theorem weak_mask (α : Type u) (diff : ∃ x y : α, x ≠ y)
    (n D K : Nat) (few : K ≤ 1) (space : K ≤ D) (S : Int → Prop) :
    reliable α n D K S ↔ coversAll n S := by sorry

theorem fixed_start (α : Type u) (n : Nat) (S : Int → Prop) :
    reliable α n 0 1 S := by sorry

def reliableAt (α : Type u) (n D K f : Nat) (S : Int → Prop) : Prop :=
  ∀ X Y : Int → α, manyCopies X Y n D K →
    reads X Y n f S → copyAt X Y n f

def mustRead (n D k f : Nat) (i : Int) : Prop :=
  n ≤ D-k ∨ (f : Int)+i+k < D ∨ (n : Int)+k ≤ f+i

def localRule (n D k f : Nat) (S : Int → Prop) : Prop :=
  (∀ i : Int, 0 ≤ i → i < n → mustRead n D k f i → S i) ∧
    (D-k < n → D=2*k → f=k → k%2=1 → ∃ i : Int, 0 ≤ i ∧ i < n ∧ S i)

theorem optimal_at (α : Type u) (diff : ∃ x y : α, x ≠ y) (n D k f : Nat)
    (two : 2 ≤ k) (space : k ≤ D) (ok : f ≤ D) (S : Int → Prop) :
    reliableAt α n D (k+1) f S ↔ localRule n D k f S := by sorry

def arc (n : Nat) (S : Int → Prop) (p h a b : Int) : Prop :=
  ∃ i : Int, 0 ≤ i ∧ i < n ∧ S i ∧ a = i%p ∧ b = (i+h)%p

def connected (n : Nat) (S : Int → Prop) (p h : Int) : Prop :=
  ∀ r : Int, 0 ≤ r → r < p → Relation.EqvGen (arc n S p h) r ((r+h)%p)

def pairRule (n D f : Nat) (S : Int → Prop) : Prop :=
  (∀ i : Int, 0 ≤ i → i < n → mustRead n D 1 f i → S i) ∧
    (D ≤ n → ∀ a b : Nat, a < f → f < b → b ≤ D →
      connected n S ((b:Int)-a) ((f:Int)-a))

theorem optimal_two (α : Type u) (diff : ∃ x y : α, x ≠ y) (n D f : Nat)
    (space : 1 ≤ D) (ok : f ≤ D) (S : Int → Prop) :
    reliableAt α n D 2 f S ↔ pairRule n D f S := by sorry

end DiscreteTheory.Rows
