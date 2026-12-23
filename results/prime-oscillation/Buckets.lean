module
public import Contributions

@[expose] public section
namespace PrimePowerOsc
open Finset

def height (p n : ℕ) := Nat.log p (2^n)
def cell (p n : ℕ) := 2^n / p^height p n

theorem cell_lt {p : ℕ} (hp : 1 < p) (n : ℕ) : cell p n < p := by
  rw [cell, Nat.div_lt_iff_lt_mul (by positivity),mul_comm, ← pow_succ]
  exact Nat.lt_pow_succ_log_self hp _

theorem cell_lower {p : ℕ} (_hp : 1 < p) (n : ℕ) :
    cell p n * p^height p n ≤ 2^n :=
  Nat.div_mul_le_self _ _

theorem cell_upper {p : ℕ} (hp : 1 < p) (n : ℕ) :
    2^n ≤ 2 * (cell p n * p^height p n) := by
  have h0 : 0 < p^height p n := by positivity
  have hc : 1 ≤ cell p n := by
    rw [cell,Nat.le_div_iff_mul_le h0,one_mul]
    exact Nat.pow_log_le_self _ (by positivity)
  have h1 : 2^n < (cell p n + 1) * p^height p n :=
    (Nat.div_lt_iff_lt_mul h0).mp (show cell p n < cell p n+1 by omega)
  rw [← mul_assoc]
  exact h1.le.trans (Nat.mul_le_mul_right _ (by omega))

theorem near {p a d : ℕ} (hp : 1 < p) (he : cell p (a+d) = cell p a) :
    ∃ b, p^b ≤ 2^(d+1) ∧ 2^d ≤ 2*p^b := by
  have hm : height p a ≤ height p (a+d) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hm
  have lo := cell_lower hp (a+d)
  have hi := cell_upper hp (a+d)
  rw [he,hb,pow_add,pow_add,← mul_assoc] at lo hi
  refine ⟨b,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left (c:=2^a) _ (by positivity)
    calc
      2^a * p^b ≤ 2 * (cell p a * p^height p a) * p^b :=
        Nat.mul_le_mul_right _ (cell_upper hp a)
      _ ≤ 2 * (2^a * 2^d) := by rw [mul_assoc];exact Nat.mul_le_mul_left 2 lo
      _ = 2^a * 2^(d+1) := by ring
  · apply Nat.le_of_mul_le_mul_left (c:=2^a) _ (by positivity)
    refine hi.trans ?_
    rw [show 2^a*(2*p^b) = 2*(2^a*p^b) by ring]
    rw [mul_assoc 2 (cell p a), ← mul_assoc (cell p a)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (cell_lower hp a))

theorem large_mass {p a d : ℕ} (hp : 1 < p) (hp' : p ≤ 2^(d+1))
    (he : cell p (a+d) = cell p a) :
    1/(p:ℝ) ≤ 4 * mass p (d+1) := by
  obtain ⟨b,hb,hs⟩ := near hp he
  have hl : b ≤ Nat.log p (2^(d+1)) := Nat.le_log_of_pow_le hp hb
  have hpos : 1 ≤ Nat.log p (2^(d+1)) := Nat.le_log_of_pow_le hp (by simpa using hp')
  have h : 2^(d+1) ≤ 4 * (p^(Nat.log p (2^(d+1))-1) * p) := by
    rw [← pow_succ, Nat.sub_add_cancel hpos]
    have heq : 2^(d+1) = (2:ℕ)^d * 2 := pow_succ _ _
    have hv := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (show 0 < p by omega) hl)
    omega
  rw [mass,ite_eq_left hp',← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul, mul_assoc]
  exact_mod_cast h

end PrimePowerOsc
