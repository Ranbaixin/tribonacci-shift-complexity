module
public import Buckets

@[expose] public section
namespace PrimePowerOsc
open Finset

theorem reciprocals (C : ℝ) :
    ∃ K, C < ∑ p ∈ Nat.primesBelow K, 1 / (p:ℝ) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c:=C) (fun n => ?_) ?_
  · rw [Set.indicator_apply]
    split <;> positivity
  · intro K
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Nat.primesBelow, sum_filter] using h K

theorem first_cells (K : ℕ) :
    ∃ S : ℕ, ∀ n, ∃ a ≤ S, ∀ p ∈ Nat.primesBelow K, cell p n = cell p a := by
  let f : ℕ → (p : ↥(Nat.primesBelow K)) → Fin p.val :=
    fun i p => ⟨cell p.val i, cell_lt (Nat.mem_primesBelow.mp p.property).2.one_lt _⟩
  let w : Set.range f → ℕ := fun y => Classical.choose y.property
  obtain ⟨S,hS⟩ := (Set.finite_range w).bddAbove
  refine ⟨S,fun n => ?_⟩
  let y : Set.range f := ⟨f n,n,rfl⟩
  have hw : f (w y) = f n := Classical.choose_spec y.property
  refine ⟨w y, hS (Set.mem_range_self y), fun p hp => ?_⟩
  exact congrArg Fin.val (congrFun hw.symm ⟨p,hp⟩)

theorem high_sample (C : ℝ) : ∃ D : ℕ, ∀ M : ℕ,
    ∃ n, M ≤ n ∧ n ≤ M+D ∧ C < sample n := by
  obtain ⟨K,hK⟩ := reciprocals (4*C)
  obtain ⟨S,hS⟩ := first_cells K
  refine ⟨S+K+1,fun M => ?_⟩
  obtain ⟨a,ha,he⟩ := hS (M+S+K)
  let d := M+S+K-a
  have hc : a+d = M+S+K := by dsimp [d];omega
  have hd : M+K ≤ d := by dsimp [d];omega
  refine ⟨d+1,by omega,by omega,?_⟩
  have hl : K ≤ 2^(d+1) := by have := Nat.lt_two_pow_self (n:=d+1);omega
  have hs : Nat.primesBelow K ⊆ Nat.primesLE (2^(d+1)) := by
    intro p hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.mem_primesBelow.mp hp).1.le.trans hl, (Nat.mem_primesBelow.mp hp).2⟩
  have h2 : (∑ p ∈ Nat.primesBelow K, 1 / (p:ℝ)) ≤ 4 * sample (d+1) := by
    rw [sample_eq,mul_sum]
    calc
      _ ≤ ∑ p ∈ Nat.primesBelow K, 4 * mass p (d+1) :=
        sum_le_sum fun p hp => large_mass (Nat.one_lt_of_mem_primesLE (hs hp))
          (Nat.mem_primesLE.mp (hs hp)).1 (by rw [hc]; exact he p hp)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
        mul_nonneg (by norm_num) (mass_nonneg _ _)
  linarith only [hK,h2]

end PrimePowerOsc
