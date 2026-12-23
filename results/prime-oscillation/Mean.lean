module
public import Blocks

@[expose] public section
namespace PrimePowerOsc
open Finset


theorem cost_partial (N m : ℕ) :
    ∑ p ∈ Nat.primesLE (2^(m+7)), ∑ n ∈ range N, mass p n ≤
      13178 * (N/10000:ℝ) + 8*N/13 - 8*N/(2*(m:ℝ)+13) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,mul_zero,zero_add,zero_add,add_sub_cancel_right]
    exact le_trans (sum_le_sum fun p hp => sum_mass (Nat.one_lt_of_mem_primesLE hp) N) (fee_total N)
  | succ m ih =>
    have hs : ∑ p ∈ block (m+7), ∑ n ∈ range N, mass p n ≤
        ∑ p ∈ block (m+7), cost N p := by
      refine sum_le_sum fun p hp => ?_
      have h := Nat.one_lt_of_mem_primesLE (mem_sdiff.mp hp).1
      exact le_trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mass_nonneg p N))) (per_prime h N)
    have hh := hs.trans (block_sum N (m+7) (by omega))
    rw [block, Nat.cast_add,Nat.cast_ofNat,show 2*((m:ℝ)+7)-1=2*m+13 by ring,
      show 2*((m:ℝ)+7)+1=2*(m+1)+13 by ring] at hh
    rw [← sum_sdiff (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide)
      (show m+7 ≤ m.succ+7 by omega))), Nat.cast_succ]
    rw [show m.succ+7=m+7+1 by omega]
    linarith only [ih,hh]

theorem mean (N : ℕ) : ∑ n ∈ range N, sample n ≤ (13178/10000+8/13)*(N:ℝ) := by
  calc
    _ = ∑ n ∈ range N, ∑ p ∈ Nat.primesLE (2^(N+7)), mass p n :=
      sum_congr rfl fun n hn => sample_extend (by have := mem_range.mp hn; omega)
    _ = ∑ p ∈ Nat.primesLE (2^(N+7)), ∑ n ∈ range N, mass p n := sum_comm
    _ ≤ _ := by
      have h := (cost_partial N N).trans (sub_le_self _ (by positivity))
      linarith only [h,Nat.cast_nonneg (α:=ℝ) N]

/-- More than one in 32 exponents in every nonempty prefix has ratio below two. -/
theorem density (N : ℕ) (hn : 0 < N) :
    N < 32 * #{n ∈ range N | W (2^n) < 2*2^n} := by
  let a := (range N).filter (fun n => W (2^n) < 2*2^n)
  let b := range N \ a
  have ht : a ⊆ range N := filter_subset _ _
  have he : #b + #a = N := by
    rw [show b = _ from rfl,card_sdiff_of_subset ht,Nat.sub_add_cancel (card_le_card ht),card_range]
  have h : (b.card:ℝ) * 2 ≤ ∑ n ∈ range N, sample n := by
    calc
      _ = ∑ _n ∈ b, (2:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ b, sample n := by
        refine sum_le_sum fun n hn' => ?_
        obtain ⟨hn1,hn2⟩ := mem_sdiff.mp hn'
        have h1 : 2*2^n ≤ W (2^n) := le_of_not_gt fun hu => hn2 (mem_filter.mpr ⟨hn1,hu⟩)
        rw [sample,le_div_iff₀ (by positivity)]
        exact_mod_cast h1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by unfold sample; positivity
  have he' : (b.card:ℝ) + (a.card:ℝ) = N := by exact_mod_cast he
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hx : (N:ℝ) < 32 * (a.card:ℝ) := by linarith only [he',h,hp,mean N]
  exact_mod_cast hx

theorem low_sample (M : ℕ) : ∃ n : ℕ, M ≤ n ∧ n ≤ 32*M ∧ W (2^n) < 2*2^n := by
  by_cases hz : M=0
  · have he : Nat.primesLE 1 = ∅ := by decide
    exact ⟨0,by omega,by omega,by norm_num [W,he]⟩
  have hb := density (32*M) (by positivity)
  by_contra! hx
  have hs : {n ∈ range (32*M) | W (2^n) < 2*2^n} ⊆ range M := by
    intro n hn
    obtain ⟨ht,hl⟩ := mem_filter.mp hn
    rw [mem_range] at ht ⊢
    exact lt_of_not_ge (fun h => not_lt_of_ge (hx n h ht.le) hl)
  have hcard := card_le_card hs
  rw [card_range] at hcard
  omega

end PrimePowerOsc
