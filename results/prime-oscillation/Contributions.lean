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

noncomputable def mass (p n : ℕ) : ℝ :=
  if p ≤ 2^n then ((p ^ (Nat.log p (2 ^ n) - 1) : ℕ) : ℝ) / 2^n else 0

noncomputable def sample (n : ℕ) := (W (2^n) : ℝ) / 2^n

theorem mass_nonneg (p n : ℕ) : 0 ≤ mass p n := by
  unfold mass
  split <;> positivity

theorem sample_eq (n : ℕ) :
    sample n = ∑ p ∈ Nat.primesLE (2^n), mass p n := by
  unfold sample W
  rw [Nat.cast_sum, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun p hp => by
    rw [mass, ite_eq_left (Nat.mem_primesLE.mp hp).1, div_eq_mul_inv]

theorem sample_extend {n N : ℕ} (h : n ≤ N) :
    sample n = ∑ p ∈ Nat.primesLE (2^N), mass p n := by
  rw [sample_eq]
  refine sum_subset (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) h)) ?_
  intro p hp hx
  have ne : ¬p ≤ 2^n := fun he => hx (Nat.mem_primesLE.mpr ⟨he,(Nat.mem_primesLE.mp hp).2⟩)
  exact ite_eq_right ne

theorem mass_le {p : ℕ} (hp : 1 < p) (n : ℕ) : mass p n ≤ 1/(p:ℝ) := by
  unfold mass
  split
  next he =>
    have hl : 1 ≤ Nat.log p (2^n) := Nat.le_log_of_pow_le hp (by simpa using he)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hx : p^(Nat.log p (2^n) - 1) * p ≤ 2^n := by
      rw [← pow_succ, Nat.sub_add_cancel hl]
      exact Nat.pow_log_le_self _ (by positivity)
    exact_mod_cast hx
  next => positivity

theorem gain {p : ℕ} (hp : 1 < p) (n : ℕ) :
    2*mass p (n+1) ≤ mass p n +
      (2 / (p:ℝ)) * ((Nat.log p (2^(n+1)) : ℝ) - Nat.log p (2^n)) := by
  have h : Nat.log p (2^n) ≤ Nat.log p (2^(n+1)) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (by omega))
  rcases eq_or_lt_of_le h with h|h
  · rw [h, sub_self, mul_zero, add_zero]
    unfold mass
    rw [h]
    by_cases hn : p ≤ 2^n
    · rw [ite_eq_left hn, ite_eq_left (hn.trans (Nat.pow_le_pow_right (by decide) (by omega)))]
      rw [pow_succ (2:ℝ)]
      apply le_of_eq
      field_simp
    · have hv : ¬p ≤ 2^(n+1) := by
        intro he
        have hl : 1 ≤ Nat.log p (2^(n+1)) := Nat.le_log_of_pow_le hp (by simpa using he)
        have := Nat.log_eq_zero_iff.mpr (Or.inl (lt_of_not_ge hn))
        omega
      simp [hn,hv]
  · have ht : (1:ℝ) ≤ (Nat.log p (2^(n+1)) : ℝ) - Nat.log p (2^n) := by
      rw [le_sub_iff_add_le,add_comm]
      exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2/(p:ℝ) by positivity)
    rw [mul_one] at hm
    have hg := mass_le hp (n+1)
    refine le_trans (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← mul_div_assoc, mul_one]
    exact hm.trans (le_add_of_nonneg_left (mass_nonneg p n))

theorem per_prime {p : ℕ} (hp : 1 < p) (N : ℕ) :
    (∑ n ∈ range N, mass p n) + 2*mass p N ≤
      (2/(p:ℝ)) * (Nat.log p (2^N) : ℝ) := by
  induction N with
  | zero =>
    have he : ¬p ≤ 1 := not_le_of_gt hp
    simp [mass,he]
  | succ N ih =>
    rw [sum_range_succ]
    have h := gain hp N
    rw [mul_sub] at h
    linarith only [h,ih]

end PrimePowerOsc
