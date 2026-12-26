module
public import ShiftFlag

/-! The first repeated power already sends the sum to the common intersection. -/
@[expose] public section
namespace NP13

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem cycle_flag (T : V →ₗ[ℚ] V) (U F : ℕ → Submodule ℚ V)
    {D a b r : ℕ} (hD : 0 < D) (per : ∀ j, U (j+D) = U j)
    (base : F 0 ≤ ⨅ j, U j) (top : (⨆ j, U j) ≤ F r)
    (shift : ∀ j x, x ∈ U j → T x ∈ U (j+1))
    (stable : ∀ i x, x ∈ F i → T x ∈ F i)
    (drop : ∀ i, i < r → ∀ x, x ∈ F (i+1) → T (T x) - T x ∈ F i)
    (hb : 0 < b) (cycle : ∀ x, T^[a+b] x = T^[a] x) (x : V) (hx : x ∈ ⨆ j, U j) :
    T^[a] x ∈ ⨅ j, U j := by
  have roll (k : ℕ) : T^[k*b] (T^[a] x) = T^[a] x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih,
        ← Function.iterate_add_apply, Nat.add_comm, cycle x]
  have fixed {y : V} (back : T^[b] y = y) : ∀ k, T^[k*b] y = y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, back, ih]
  let p := (a+1)*b
  have hp : 0 < p := Nat.mul_pos (Nat.zero_lt_succ a) hb
  have idem (z : V) : T^[p] (T^[p] z) = T^[p] z := by
    have pa : a ≤ p := Nat.le_trans (Nat.le_succ a) (Nat.le_mul_of_pos_right _ hb)
    refine fixed ?_ (a+1)
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le pa
    rw [hn, Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.add_comm b a, cycle]
  have hy : T^[a] x ∈ ⨆ j, U j := by
    have hop (y : V) (h : y ∈ ⨆ j, U j) : T y ∈ ⨆ j, U j := by
      suffices (⨆ j, U j) ≤ Submodule.comap T (⨆ j, U j) from this h
      exact iSup_le fun j y hy => (le_iSup U (j+1)) (shift j y hy)
    exact Nat.rec (motive := fun k => T^[k] x ∈ ⨆ j, U j) hx
      (fun k ih => by rw [Function.iterate_succ_apply']; exact hop _ ih) a
  have res := shift_flag_apply T U F hD per base top shift stable drop hp idem _ hy
  exact (roll (a+1)) ▸ res

end NP13
