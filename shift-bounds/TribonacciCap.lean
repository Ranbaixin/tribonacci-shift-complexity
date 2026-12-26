import Growth
namespace Tribonacci.Growth
theorem step (n : ℕ) : n < 2 * ((n - 3) / 2) + 5 := by
  omega
theorem cap (s n : ℕ) (m : Machine n) (ok : ∀ w, observe m w = shiftedBy s w) :
    s ≤ cut ((n-3)/2) ∧ s < 2^((n-3)/2) := by
  have b : s ≤ cut ((n-3)/2) := by
    apply Nat.le_of_not_gt
    intro h
    exact (Nat.not_le_of_lt (step n)) (lower s _ h n m ok)
  exact ⟨b,Nat.lt_of_le_of_lt b (cut_pow _)⟩
end Tribonacci.Growth
