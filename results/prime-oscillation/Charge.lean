module
public import Contributions

@[expose] public section
namespace PrimePowerOsc
open Finset


noncomputable def fee (p : ℕ) := 2*((p:ℝ)-1)/p^2

theorem inactive {p N : ℕ} (e : 2^N < p) :
    ∑ n ∈ range (N+1), mass p n = 0 := by
  refine sum_eq_zero fun n hn => ?_
  have h : 2^n < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
    (Nat.le_of_lt_succ (mem_range.mp hn))) e
  simp [mass,not_le.mpr h]

theorem jump {p n : ℕ} (hp : 1 < p) (hn : p ≤ 2^n) :
    2*mass p (n+1) ≤ mass p n + fee p *
      ((Nat.log p (2^(n+1)) : ℝ) - Nat.log p (2^n)) := by
  have h : Nat.log p (2^n) ≤ Nat.log p (2^(n+1)) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (by omega))
  rcases eq_or_lt_of_le h with h|h
  · have hc := gain hp n
    rw [h,sub_self,mul_zero] at hc ⊢
    exact hc
  have h' : Nat.log p (2^(n+1)) = Nat.log p (2^n)+1 := by
    refine le_antisymm ?_ h
    rw [pow_succ, ← Nat.log_mul_base hp (by positivity)]
    exact Nat.log_mono_right (Nat.mul_le_mul_left _ hp)
  have he : 2 * mass p (n+1) = p * mass p n := by
    have hl : 1 ≤ Nat.log p (2^n) := Nat.log_pos hp hn
    have hj : p ≤ 2^(n+1) := hn.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [mass, mass, ite_eq_left hn, ite_eq_left hj, h', Nat.add_sub_cancel, pow_succ (2:ℝ)]
    have t : p^(Nat.log p (2^n)) = p^(Nat.log p (2^n)-1)*p := by
      rw [← pow_succ,Nat.sub_add_cancel hl]
    rw [t,Nat.cast_mul]
    field_simp
  rw [h',Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one]
  have hr : 1 < (p:ℝ) := by exact_mod_cast hp
  have hb := mul_le_mul_of_nonneg_left (mass_le hp (n+1)) (sub_nonneg.mpr hr.le)
  unfold fee
  field_simp at hb ⊢
  have hm := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr.le)
  have ht : 2*mass p (n+1)*p=p*mass p n*p := congrArg (·*(p:ℝ)) he
  linarith only [hm,ht]

theorem charged {p : ℕ} (hp : 1 < p) (N : ℕ) (h : p ≤ 2^N) :
    (∑ n ∈ range N, mass p n) + 2*mass p N ≤
      fee p * (Nat.log p (2^N) : ℝ) + 2 / (p:ℝ)^2 := by
  induction N with
  | zero => simp at h; omega
  | succ n ih =>
    by_cases hn : p ≤ 2^n
    · rw [sum_range_succ]
      have hj := jump hp hn
      rw [mul_sub] at hj
      linarith only [hj, ih hn]
    rw [inactive (lt_of_not_ge hn),zero_add]
    have hpos : 1 ≤ (Nat.log p (2^(n+1)):ℝ) := by exact_mod_cast Nat.log_pos hp h
    have hr : 1 < (p:ℝ) := by exact_mod_cast hp
    have he := mul_le_mul_of_nonneg_left hpos (show 0 ≤ fee p by
      unfold fee; exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.le)) (sq_nonneg _))
    calc
      2*mass p (n+1) ≤ 2*(1/(p:ℝ)) := by gcongr;exact mass_le hp _
      _ = fee p * 1 + 2 / (p:ℝ)^2 := by unfold fee;field_simp;ring
      _ ≤ _ := add_le_add_left he _

theorem sum_mass {p : ℕ} (hp : 1 < p) (N : ℕ) :
    ∑ n ∈ range N, mass p n ≤ fee p * (Nat.log p (2^N) : ℝ) := by
  by_cases hn : p ≤ 2^N
  · have h : 1 / (p:ℝ)^2 ≤ mass p N := by
      rw [mass, ite_eq_left hn, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      have he : 2^N ≤ p^(Nat.log p (2^N)-1)*p^2 := by
        have ht := Nat.log_pos hp hn
        rw [← pow_add,show Nat.log p (2^N)-1+2 = (Nat.log p (2^N)).succ by omega]
        exact (Nat.lt_pow_succ_log_self hp _).le
      exact_mod_cast he
    have hc := charged hp N hn
    rw [show (2:ℝ)/p^2 = 2*(1/(p:ℝ)^2) by ring] at hc
    linarith only [hc,h]
  · have he := inactive (lt_of_not_ge hn)
    rw [sum_range_succ,show mass p N=0 by simp [mass,hn],add_zero] at he
    rw [he,Nat.log_eq_zero_iff.mpr (Or.inl (lt_of_not_ge hn)), Nat.cast_zero,mul_zero]

end PrimePowerOsc
