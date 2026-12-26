import Offset
import OffsetGeneral
import MultinacciCap
import TribonacciCap

/-- With the d-bonacci slope fixed, d is the greatest admissible subtraction
    in the arithmetic inversion. No state-minimality claim is made. -/
theorem sharpSubtraction (d b : ℕ) (hd : 2 ≤ d) :
    (∀ n : ℕ, n < (d-1) * ((n-b)/(d-1)) + (d+(d-1))) ↔ b ≤ d := by
  rw [OffsetGeneral.cap (d-1) b _ (by omega)]
  omega

theorem triThreshold (b : Nat) :
    (∀ n : Nat, n < 2 * ((n - b) / 2) + 5) ↔ b ≤ 3 := by
  rw [ceilOffset]
  omega
