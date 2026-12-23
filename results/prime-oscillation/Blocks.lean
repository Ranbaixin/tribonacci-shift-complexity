module
public import Fees

@[expose] public section
namespace PrimePowerOsc
open Finset

def block (k : ℕ) := Nat.primesLE (2^(k+1)) \ Nat.primesLE (2^k)

theorem block_low {k p : ℕ} (h : p ∈ block k) : 2^k < p := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  exact lt_of_not_ge fun hf => hb (Nat.mem_primesLE.mpr ⟨hf,(Nat.mem_primesLE.mp ha).2⟩)

theorem block_bound (k : ℕ) : k * (block k).card ≤ 2 * 2^k := by
  have hs : Nat.primesLE (2^k) ⊆ Nat.primesLE (2^(k+1)) :=
    Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (by omega))
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
  calc
    2 ^ (k * (block k).card) = ∏ _p ∈ block k, (2:ℕ)^k := by rw [pow_mul, prod_const]
    _ ≤ ∏ p ∈ block k, p := prod_le_prod fun _ h => (block_low h).le
    _ ≤ 2 ^ (2 * 2^k) := by
      apply Nat.le_of_mul_le_mul_left _ (primorial_pos (2^k))
      rw [mul_comm (primorial _),primorial_eq_prod_primesLE,block,prod_sdiff hs,
        ← primorial_eq_prod_primesLE,pow_succ, mul_comm (2^k) 2,two_mul]
      exact le_trans (primorial_add_le le_rfl)
        (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))

noncomputable def cost (N p : ℕ) := (2/(p:ℝ)) * (Nat.log p (2^N) : ℝ)

theorem cost_bound {p k : ℕ} (hp : p ∈ block k) (N : ℕ) (hk : 0 < k) :
    cost N p ≤ 2*(N:ℝ) / ((k:ℝ) * 2^k) := by
  have hp' := block_low hp
  have hlog : k * Nat.log p (2^N) ≤ N := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hp'.le _).trans (Nat.pow_log_le_self _ (by positivity))
  have hp0 : 0 < p := lt_trans (by positivity) hp'
  have key : (k:ℝ) * Nat.log p (2^N) * 2^k ≤ (N:ℝ) * p :=
    mul_le_mul (by exact_mod_cast hlog) (by exact_mod_cast hp'.le) (by positivity) (by positivity)
  unfold cost
  field_simp
  linarith only [key]

theorem block_sum (N k : ℕ) (hk : 1 < k) :
    ∑ p ∈ block k, cost N p ≤ 8*(N:ℝ)/(2*(k:ℝ)-1) - 8*(N:ℝ)/(2*(k:ℝ)+1) := by
  have h := sum_le_card_nsmul (block k) (cost N) _ (fun _ hp => cost_bound hp N (by omega))
  rw [nsmul_eq_mul] at h
  have hc : (k:ℝ) * (block k).card ≤ 2 * 2^k := by exact_mod_cast block_bound k
  have hr : 1 < (k:ℝ) := by exact_mod_cast hk
  apply h.trans
  calc
    _ ≤ 4*(N:ℝ)/(k:ℝ)^2 := by
      have he := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) N)
      field_simp
      linarith only [he]
    _ ≤ _ := by
      have h0 : 0 < (k:ℝ)*2-1 := by linarith
      field_simp
      linarith only [Nat.cast_nonneg (α:=ℝ) N]

end PrimePowerOsc
