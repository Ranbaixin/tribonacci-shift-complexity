import MultiGrowth
namespace OffsetGeneral
theorem step (a b c : ℕ) (ha : 0 < a) (h : b + (a - 1) < c) :
    b + a ≤ c := by
  omega
theorem cap (a b c : ℕ) (ha : 0 < a) :
    (∀ n : ℕ, n < a * ((n - b) / a) + c) ↔ b + a ≤ c := by
  constructor
  · intro h
    apply step a b c ha
    have t := h (b + (a - 1))
    rw [Nat.add_sub_cancel_left, Nat.div_eq_of_lt (by omega : a - 1 < a),
        Nat.mul_zero, Nat.zero_add] at t
    exact t
  · intro h n
    have t := Nat.lt_mul_div_succ (n - b) ha
    rw [Nat.mul_add, Nat.mul_one] at t
    omega
end OffsetGeneral
