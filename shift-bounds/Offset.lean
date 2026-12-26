theorem ceilOffset (b c : Nat) : (∀ n : Nat, n < 2 * ((n - b) / 2) + c) ↔ b + 2 ≤ c := by
  constructor
  intro h
  have t := h (b + 1)
  omega
  intro h
  intro n
  omega
