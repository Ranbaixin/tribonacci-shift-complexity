import MultiGrowth
namespace Multinacci
theorem step (n d q : ℕ) (h : n - d < q) : n < d + q := by
  omega
theorem cap (d s n : ℕ) (hd : 2 ≤ d) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy d s w) :
    s ≤ cut d ((n-d)/(d-1)) ∧ s < 2^((n-d)/(d-1)) := by
  have b : s ≤ cut d ((n-d)/(d-1)) := by
    apply Nat.le_of_not_gt
    intro h
    have pos : 0 < d-1 := by omega
    have lt := step n d _ (Nat.lt_mul_div_succ (n-d) pos)
    exact (Nat.not_le_of_lt lt) (lower d s _ hd h n m ok)
  exact ⟨b,Nat.lt_of_le_of_lt b (cut_pow d _)⟩
end Multinacci
