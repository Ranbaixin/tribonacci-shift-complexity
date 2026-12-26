module
/- Keep this one target in the same Init-only context as Offset.lean. -/
@[expose] public section
theorem ceilOffset (b c : Nat) : (∀ n : Nat, n < 2 * ((n - b) / 2) + c) ↔ b + 2 ≤ c := by sorry
