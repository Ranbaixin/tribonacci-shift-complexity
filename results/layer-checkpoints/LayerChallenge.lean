module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Totient

@[expose] public section
namespace NP13
variable {Q B : Type} {k : ℕ}

def At (φ : Q → List Q) (h : Q → B) (n : ℕ) (x y : Q) : Prop :=
  (((fun w : List Q => w.flatMap φ)^[n]) [x]).map h =
  (((fun w : List Q => w.flatMap φ)^[n]) [y]).map h

noncomputable def R (φ : Q → List Q) (h : Q → B) : ℕ :=
  Nat.card (Set.range (At φ h))

def Tail (φ : Q → List Q) (h : Q → B) (d : ℕ) : Prop :=
  ∃ s, ∀ n, s ≤ n → At φ h n = At φ h (n+d)

def Least {Q B : Type} (φ : Q → List Q) (h : Q → B) (d : ℕ) : Prop :=
  0 < d ∧ Tail φ h d ∧ ∀ e, 0 < e → Tail φ h e → d ≤ e

def charge (q : ℕ) := if 2 < q then q.totient else 0

def weight (N : ℕ) := ∑ p ∈ N.primeFactors, charge (p ^ N.factorization p)

/-- The set of orders may be empty. A positive rank allowance is still required. -/
structure CostBlock where
  a : ℕ
  orders : Finset ℕ
  r : ℕ
  b : ℕ
  a_pos : 0 < a
  orders_pos : ∀ d ∈ orders, 0 < d
  r_pos : 0 < r
  phi_le : (∑ d ∈ orders, d.totient) ≤ r
  fits : a * r ≤ b

def CostBlock.K (J : CostBlock) : ℕ := J.orders.lcm id

def CostBlock.multiplier (J : CostBlock) : ℕ := J.a * J.K

/-- Blocks are indexed to count the dimensions of equal blocks separately.
For an empty family the outer lcm is one and the dimension sum is zero. -/
def HasBlocks (n P : ℕ) : Prop :=
  0 < P ∧ ∃ (t : ℕ) (J : Fin t → CostBlock),
    P ∣ Finset.univ.lcm (fun i => (J i).multiplier) ∧
    (∑ i, (J i).b) ≤ n - 1

theorem weight_dilate {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    max 1 (weight (a*n)) ≤ a * max 1 (weight n) := by sorry

theorem weight_of_blocks {n P : ℕ} (cert : HasBlocks n P) : weight P ≤ n - 1 := by sorry

theorem subexponential (m : ℕ) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s N : ℕ, 0 < N →
      s ≤ max 1 (n-2) * n.choose 2 → weight N ≤ n-1 → (s+N)^m < 2^n := by sorry

theorem layer_subexp_of_blocks (m : ℕ) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ (Q B : Type) [Fintype Q], n₀ ≤ Fintype.card Q →
      ∀ (k : ℕ) (φ : Q → List Q) (_ : ∀ x, (φ x).length = k) (h : Q → B),
      (∀ d, Least φ h d → HasBlocks (Fintype.card Q) d) →
        (R φ h)^m < 2^Fintype.card Q := by sorry

variable [Fintype Q]
  (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B)

def IsColumn (d : Fin k) (σ : Equiv.Perm Q) : Prop :=
  ∀ x, (φ x).get (Fin.cast (u x).symm d) = σ x

theorem permuted_period (d : Fin k) (σ : Equiv.Perm Q)
    (col : IsColumn φ u d σ) (P : ℕ) (least : Least φ h P) :
    P ∣ orderOf σ ∧ weight P ≤ Fintype.card Q - 1 := by sorry

theorem permuted_bound (d : Fin k) (σ : Equiv.Perm Q) (col : IsColumn φ u d σ) :
    R φ h ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 + orderOf σ := by sorry

theorem permuted_subexponential (m : ℕ) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ (Q B : Type) [Fintype Q], n₀ ≤ Fintype.card Q →
      ∀ (k : ℕ) (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B)
        (d : Fin k) (σ : Equiv.Perm Q), IsColumn φ u d σ →
          (R φ h)^m < 2^Fintype.card Q := by sorry

end NP13
