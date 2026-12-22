module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum

/-! Independent specification of the overlap and prescribed-table problems. -/
@[expose] public section
namespace DiscreteTheory.Rows
universe u v w z
variable {α : Type u} {M : Type v} {J : Type w} {I : Type z}

def start (Q : Int) (n : Nat) : Int := (n : Int) * Q
def row (W : Int → α) (Q : Int) (i : Nat) := fun j : Int => W (start Q i + j)
def occurs (Q : Int) (N : Nat) (X Y : Int → α) (t : Int) : Prop :=
  0 ≤ t ∧ t ≤ Q ∧ ∀ i, 0 ≤ i → i < start Q N → X i = Y (t+i)
def matchesAt (Q : Int) (U V : Int → α) (s : Int) : Prop :=
  0 ≤ s ∧ s ≤ Q ∧ ∀ i, 0 ≤ i → i < s → U (Q-s+i) = V i
def longest (Q : Int) (U V : Int → α) (s : Int) : Prop :=
  matchesAt Q U V s ∧ ∀ k, matchesAt Q U V k → k ≤ s
def witness (Q : Int) (N : Nat) (X Y : Int → α) (t : Int) : Prop :=
  ∃ i : Nat, i < N ∧
    (longest Q (row Y Q i) (row X Q i) (Q-t) ∨
     longest Q (row X Q i) (row Y Q (i+1)) t)

theorem extremal_overlap (Q : Int) (N : Nat) (X Y : Int → α) (t : Int)
    (positive : 0 < Q) (nonempty : 0 < N) (hit : occurs Q N X Y t)
    (extreme : (∀ s, occurs Q N X Y s → t ≤ s) ∨ (∀ s, occurs Q N X Y s → s ≤ t)) :
    witness Q N X Y t := by sorry

def usesRows (W : M → Int → α) (Q : Int) (n : Nat) (X : Int → α) : Prop :=
  ∀ i : Nat, i < n → ∃ a : M, ∀ j : Int, 0 ≤ j → j < Q → row X Q i j = W a j
def aligned (Q : Int) (N : Nat) (X Y : Int → α) (d : Int) : Prop :=
  -Q < d ∧ d < Q ∧ ∀ j, 0 ≤ j → j < start Q N → X j = Y (Q+d+j)
def isolated (W : M → Int → α) (Q d : Int) : Prop :=
  ∃ (n : Nat) (X Y : Int → α), 0 < n ∧ usesRows W Q n X ∧ usesRows W Q (n+2) Y ∧
    ∀ r, aligned Q n X Y r ↔ r = d

theorem isolated_bound {I : Type w} [Fintype I] [Fintype M] (W : M → Int → α)
    (Q : Int) (d : I → Int) (inj : Function.Injective d)
    (possible : ∀ i, isolated W Q (d i)) :
    Fintype.card I ≤ 4 * (Fintype.card M)^2 := by sorry

def pulse (p j : Int) : Bool := decide (j=p)
def signals {M : Type u} (P : M → Int) : Option M → Int → Bool
  | none => fun _ => false
  | some a => pulse (P a)
def covers {M : Type u} (Q : Int) (P : M → Int) : Prop :=
  (∀ a, 0 ≤ P a ∧ P a < Q) ∧
    ∀ r : Int, 0 ≤ r → r < Q → ∃ a b : M, P b - P a = r ∨ P b - P a = r-Q

theorem cyclic_pulses {M : Type u} (Q : Int) (P : M → Int) (diff : covers Q P)
    (d : Int) (l : -Q < d) (r : d < Q) : isolated (signals P) Q d := by sorry

theorem all_shifts (b : Nat) (pos : 0 < b) :
    ∃ W : Option (Fin b × Bool) → Int → Bool,
      ∀ d : Int, -(2*(b : Int)*b+1) < d → d < 2*(b : Int)*b+1 →
        isolated W (2*(b : Int)*b+1) d := by sorry

abbrev Record (M : Type v) := Nat × (Int → M) × (Int → M)
def word (W : M → Int → α) (Q : Int) (A : Int → M) (t : Int) :=
  W (A (t/Q)) (t%Q)
def answer (W : M → Int → α) (Q : Int) (r : Record M) (x y z : Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < start Q r.1 + z →
    word W Q r.2.1 (x+i) = word W Q r.2.2 (y+i)
def separated (W : J → M → Int → α) (Q : J → Int) (R : I → Record M) : Prop :=
  ∀ a b, (∀ j x y t, 0 ≤ x → x < Q j → 0 ≤ y → y < Q j → 0 ≤ t → t < Q j →
    (answer (W j) (Q j) (R a) x y t ↔ answer (W j) (Q j) (R b) x y t)) → a = b

theorem response_bound [Fintype M] [Fintype J] [Fintype I] (W : J → M → Int → α)
    (Q : J → Int) (pos : ∀ j, 0 < Q j) (R : I → Record M) (h : separated W Q R) :
    Fintype.card I ≤ 6*(Fintype.card M)^14 +
      (Fintype.card M)^28 * (2+4*(Fintype.card M)^2)^(Fintype.card J) := by sorry

end DiscreteTheory.Rows
