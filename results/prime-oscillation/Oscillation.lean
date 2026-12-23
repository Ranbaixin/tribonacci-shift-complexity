module
public import Mean
public import Returns

@[expose] public section
namespace PrimePowerOsc
open Finset

theorem W_mono : Monotone W := by
  intro m n h
  unfold W
  calc
    _ ≤ ∑ p ∈ Nat.primesLE m, p ^ (Nat.log p n - 1) := by
      refine sum_le_sum fun p hp => Nat.pow_le_pow_right (by have := Nat.one_lt_of_mem_primesLE hp;omega) ?_
      exact Nat.sub_le_sub_right (Nat.log_mono_right h) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono h) fun _ _ _ => Nat.zero_le _

theorem dyadic_mean (N : ℕ) :
    ∑ n ∈ range N, (W (2^n) : ℝ) / 2^n ≤ (31/16) * (N:ℝ) := by
  refine le_trans (mean N) ?_
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

theorem small (M : ℕ) : ∃ n : ℕ, M ≤ n ∧ n ≤ 32*M ∧ W (2^n) < 2 * 2^n :=
  low_sample M

theorem plateaux (B r : ℕ) : ∃ D : ℕ, ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ n ≤ M+D ∧
    ∀ x : ℕ, 2^n ≤ x → x ≤ 2^(n+r) → B*x < W x := by
  obtain ⟨D,hD⟩ := high_sample (B * (2:ℝ)^r)
  refine ⟨D,fun M => ?_⟩
  obtain ⟨n,hn,hb,h⟩ := hD M
  unfold sample at h
  have hs := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp h
  have ht : B * 2^r * 2^n < W (2^n) := by exact_mod_cast hs
  rw [mul_assoc, ← pow_add, add_comm] at ht
  exact ⟨n,hn,hb,fun x hx hy => lt_of_le_of_lt (Nat.mul_le_mul_left B hy)
    (ht.trans_le (W_mono hx))⟩

theorem no_escape :
    ¬ Filter.Tendsto (fun x : ℕ => (W x : ℝ) / x) Filter.atTop Filter.atTop := by
  intro h
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (h.eventually (Filter.eventually_gt_atTop 2))
  obtain ⟨n,hn,_,hx⟩ := small M
  have hp : M ≤ (2:ℕ)^n := hn.trans Nat.lt_two_pow_self.le
  have hu : (W (2^n) : ℝ) / (↑(2^n:ℕ) : ℝ) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast hx
  exact not_le.mpr (hM _ hp) hu.le

end PrimePowerOsc
