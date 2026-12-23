module
public import Charge

@[expose] public section
namespace PrimePowerOsc
open Finset


def points (p : ℕ) : ℕ := 80000*(p-1) / (p^2 * Nat.log 2 (p^4)) + 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem finite_fee : ∑ p ∈ Nat.primesLE 128, points p = 13178 := by
  decide +kernel

theorem charge_bound {p : ℕ} (hp : 1 < p) (N : ℕ) :
    fee p * (Nat.log p (2^N) : ℝ) ≤ (points p : ℝ) * (N/10000:ℝ) := by
  let t := Nat.log 2 (p^4)
  let L := Nat.log p (2^N)
  have ht : 0 < t := Nat.log_pos (by decide) (by
    have := Nat.pow_le_pow_left hp 4
    exact le_trans (by decide : 2 ≤ 2^4) this)
  have hL : t*L ≤ 4*N := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    calc
      2^(t*L) = (2^t)^L := pow_mul _ _ _
      _ ≤ (p^4)^L := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by positivity)) _
      _ = (p^L)^4 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (2^N)^4 := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by positivity)) _
      _ = 2^(4*N) := by rw [Nat.mul_comm, pow_mul]
  have he : 80000*(p-1) ≤ p^2*t*points p := (Nat.lt_mul_div_succ _ (by positivity)).le
  have hc : (2 * (p-1) * L) * 10000 ≤ points p * N * p^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t by positivity)
    calc
      _ = 80000*(p-1)*(t*L) := by ring
      _ ≤ p^2*t*points p*(4*N) := Nat.mul_le_mul he hL
      _ = _ := by ring
  unfold fee
  field_simp
  have hx : 2 * ((p:ℝ)-1) * L * 10000 ≤ points p * (N:ℝ) * (p:ℝ)^2 := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.le] at h
    push_cast at h
    exact h
  unfold L at hx
  linarith only [hx]

theorem fee_total (N : ℕ) :
    ∑ p ∈ Nat.primesLE 128, fee p * (Nat.log p (2^N) : ℝ) ≤
      13178 * (N/10000:ℝ) := by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE 128, (points p : ℝ) * (N/10000:ℝ) :=
      sum_le_sum (fun _ hp => charge_bound (Nat.one_lt_of_mem_primesLE hp) N)
    _ = _ := by rw [← sum_mul, ← Nat.cast_sum, finite_fee];norm_num

end PrimePowerOsc
