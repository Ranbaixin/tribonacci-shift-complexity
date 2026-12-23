module
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace PrimePowerOsc
open Finset

/-- Nicolas, Acta Arith. 96 (2000), p. 194, (5.24), restricted to natural inputs.
For each prime take only the last power not exceeding x, divided by the prime. -/
def W (x : ℕ) : ℕ := ∑ p ∈ Nat.primesLE x, p ^ (Nat.log p x - 1)

theorem dyadic_mean (N : ℕ) :
    ∑ n ∈ range N, (W (2^n) : ℝ) / 2^n ≤ (31/16) * (N:ℝ) := by sorry

theorem density (N : ℕ) (hn : 0 < N) :
    N < 32 * #{n ∈ range N | W (2^n) < 2*2^n} := by sorry

theorem small (M : ℕ) : ∃ n : ℕ, M ≤ n ∧ n ≤ 32*M ∧ W (2^n) < 2 * 2^n := by sorry

theorem plateaux (B r : ℕ) : ∃ D : ℕ, ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ n ≤ M+D ∧
    ∀ x : ℕ, 2^n ≤ x → x ≤ 2^(n+r) → B*x < W x := by sorry

theorem no_escape :
    ¬ Filter.Tendsto (fun x : ℕ => (W x : ℝ) / x) Filter.atTop Filter.atTop := by sorry

end PrimePowerOsc
