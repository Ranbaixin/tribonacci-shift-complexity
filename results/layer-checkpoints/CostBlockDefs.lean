module
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Totient

/-! Numerical input for the period estimate, independent of the proof modules.
A block records the gcd of return lengths, orders of nonzero eigenvalues,
a positive rank allowance, and the dimension assigned to this group.
The certificate does not refer to weight or to the number of relations. -/

@[expose] public section
namespace NP13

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

end NP13
