module
public import TribonacciSpec
public import MultinacciSpec
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Fin
public import OffsetGoal

/- Comparator input only. Imports the two original specifications and no proofs. -/
@[expose] public section
namespace Tribonacci.Growth

def cut : ℕ → ℕ
  | 0 => 0
  | k+1 => cut k + weight k

theorem step (n : ℕ) : n < 2 * ((n - 3) / 2) + 5 := by sorry

theorem cap (s n : ℕ) (m : Machine n) (ok : ∀ w, observe m w = shiftedBy s w) :
    s ≤ cut ((n-3)/2) ∧ s < 2^((n-3)/2) := by sorry

end Tribonacci.Growth
namespace Multinacci

theorem step (n d q : ℕ) (h : n - d < q) : n < d + q := by sorry

theorem cap (d s n : ℕ) (hd : 2 ≤ d) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy d s w) :
    s ≤ cut d ((n-d)/(d-1)) ∧ s < 2^((n-d)/(d-1)) := by sorry

end Multinacci
namespace OffsetGeneral

theorem step (a b c : ℕ) (ha : 0 < a) (h : b + (a - 1) < c) :
    b + a ≤ c := by sorry

theorem cap (a b c : ℕ) (ha : 0 < a) :
    (∀ n : ℕ, n < a * ((n - b) / a) + c) ↔ b + a ≤ c := by sorry

end OffsetGeneral

theorem sharpSubtraction (d b : ℕ) (hd : 2 ≤ d) :
    (∀ n : ℕ, n < (d-1) * ((n-b)/(d-1)) + (d+(d-1))) ↔ b ≤ d := by sorry

theorem triThreshold (b : Nat) :
    (∀ n : Nat, n < 2 * ((n - b) / 2) + 5) ↔ b ≤ 3 := by sorry
