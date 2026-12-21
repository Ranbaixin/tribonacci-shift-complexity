module
public import TribonacciSpec
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Fin

/- Only the comparison side. There are no imports of solution modules. -/
@[expose] public section
namespace Tribonacci.Growth

def cut : ℕ → ℕ
  | 0 => 0
  | k+1 => cut k + weight k

theorem logarithmic (s k : ℕ) (h : 2^k ≤ s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy s w) : 2*k+5 ≤ n := by sorry

theorem lower (s k : ℕ) (h : cut k < s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy s w) : 2*k+5 ≤ n := by sorry

end Tribonacci.Growth
