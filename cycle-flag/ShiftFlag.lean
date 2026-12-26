module
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Tactic.Abel

/-! A shift that induces idempotents on the layers of a filtration
    carries the sum into the intersection after any idempotent power.
    No finite-dimensionality or splitting of the filtration is needed. -/
@[expose] public section
namespace NP13

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace ShiftFlag

/-- Membership in a periodic family from some time on is membership
    in the whole family. -/
theorem all_of_tail (U : ℕ → Submodule ℚ V) {D : ℕ} (hD : 0 < D)
    (per : ∀ j, U (j+D) = U j) (x : V) (b : ℕ)
    (tail : ∀ j, b ≤ j → x ∈ U j) : x ∈ ⨅ j, U j := by
  induction b with
  | zero => exact (Submodule.mem_iInf U).mpr (fun j => tail j (Nat.zero_le _))
  | succ b ih =>
    apply ih
    intro j hj
    rw [← per j]
    exact tail _ (by omega)

/-- A periodic vector whose first difference is invariant modulo G
    is itself invariant modulo G. -/
theorem telescope (T : V →ₗ[ℚ] V) (G : Submodule ℚ V)
    (inv : ∀ z, z ∈ G → T z ∈ G) {p : ℕ} (hp : 0 < p)
    (x : V) (fix : T^[p] x = x)
    (diff : T (T x - x) - (T x - x) ∈ G) : T x - x ∈ G := by
  let y := T x - x
  have hy : T y - y ∈ G := diff
  have sum (n : ℕ) : T^[n] x - x - n • y ∈ G := by
    induction n with
    | zero => simp
    | succ n ih =>
      have scaled : n • (T y - y) ∈ G := by
        rw [← Nat.cast_smul_eq_nsmul ℚ]
        exact G.smul_mem _ hy
      have eq : T^[n+1] x - x - (n+1) • y =
          T (T^[n] x - x - n • y) + n • (T y - y) := by
        rw [Function.iterate_succ_apply', succ_nsmul, map_sub, map_sub,
          map_nsmul, nsmul_sub (T y) y n]
        unfold y
        abel
      rw [eq]
      exact G.add_mem (inv _ ih) scaled
  have h := sum p
  rw [fix, sub_self, zero_sub, G.neg_mem_iff, ← Nat.cast_smul_eq_nsmul ℚ,
    G.smul_mem_iff (Nat.cast_ne_zero.mpr hp.ne' : (p : ℚ) ≠ 0)] at h
  exact h

/-- On a periodic vector in the filtered part, T acts as the identity
    modulo the bottom space G. -/
theorem periodic_fixed (T : V →ₗ[ℚ] V) (G : Submodule ℚ V)
    (F : ℕ → Submodule ℚ V) {p r : ℕ} (hp : 0 < p)
    (inv : ∀ z, z ∈ G → T z ∈ G) (base : F 0 ≤ G)
    (stable : ∀ i x, x ∈ F i → T x ∈ F i)
    (drop : ∀ i, i < r → ∀ x, x ∈ F (i+1) → T (T x) - T x ∈ F i)
    (x : V) (hx : x ∈ F r) (fix : T^[p] x = x) : T x - x ∈ G := by
  induction r generalizing x with
  | zero => exact G.sub_mem (inv _ (base hx)) (base hx)
  | succ i ih =>
    let y := T x - x
    have fy : T^[p] y = y := by
      unfold y
      rw [← Module.End.pow_apply, map_sub, Module.End.pow_apply, Module.End.pow_apply,
        ← Function.iterate_succ_apply, Function.iterate_succ_apply', fix]
    have inside (n : ℕ) : T^[n] (T y) ∈ F i := by
      induction n with
      | zero =>
        change T (T x - x) ∈ F i
        rw [map_sub]
        exact drop i (Nat.lt_succ_self i) _ hx
      | succ n hn =>
        rw [Function.iterate_succ_apply']
        exact stable i _ hn
    have hy := inside (p-1)
    rw [← Function.iterate_succ_apply, show Nat.succ (p-1) = p by omega, fy] at hy
    exact telescope T G inv hp x fix (ih (fun j hj => drop j (by omega)) y hy fy)

/-- A fixed vector modulo the common intersection which belongs to
    one layer belongs to all layers. -/
theorem spread (T : V →ₗ[ℚ] V) (U : ℕ → Submodule ℚ V)
    {D : ℕ} (hD : 0 < D) (per : ∀ j, U (j+D) = U j)
    (shift : ∀ j x, x ∈ U j → T x ∈ U (j+1))
    (x : V) (diff : T x - x ∈ ⨅ j, U j) (a : ℕ) (hx : x ∈ U a) :
    x ∈ ⨅ j, U j := by
  apply all_of_tail U hD per x a
  intro j hj
  induction hj with
  | refl => exact hx
  | @step j _ ih =>
    have h := (U (j+1)).sub_mem (shift j _ ih) ((Submodule.mem_iInf U).mp diff (j+1))
    rwa [sub_sub_cancel] at h

end ShiftFlag

/-- A positive idempotent power of the shift maps the sum of the
    periodic family into its common intersection. -/
theorem shift_flag (T : V →ₗ[ℚ] V) (U F : ℕ → Submodule ℚ V)
    {D p r : ℕ} (hD : 0 < D) (per : ∀ j, U (j+D) = U j)
    (base : F 0 ≤ ⨅ j, U j) (top : (⨆ j, U j) ≤ F r)
    (shift : ∀ j x, x ∈ U j → T x ∈ U (j+1))
    (stable : ∀ i x, x ∈ F i → T x ∈ F i)
    (drop : ∀ i, i < r → ∀ x, x ∈ F (i+1) → T (T x) - T x ∈ F i)
    (hp : 0 < p) (idem : ∀ x, T^[p] (T^[p] x) = T^[p] x) :
    Submodule.map (T ^ p : Module.End ℚ V) (⨆ j, U j) ≤ ⨅ j, U j := by
  have inv (z : V) (hz : z ∈ ⨅ j, U j) : T z ∈ ⨅ j, U j := by
    apply ShiftFlag.all_of_tail U hD per (T z) 1
    intro j hj
    obtain _ | j := j
    · omega
    · exact shift j _ ((Submodule.mem_iInf U).mp hz j)
  apply Submodule.map_le_iff_le_comap.mpr
  apply iSup_le
  intro j x hx
  rw [Submodule.mem_comap, Module.End.pow_apply]
  have along (n : ℕ) : T^[n] x ∈ U (j+n) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact shift _ _ ih
  have hy : T^[p] x ∈ F r := top ((le_iSup U (j+p)) (along p))
  have diff := ShiftFlag.periodic_fixed T _ F hp inv base stable drop _ hy (idem x)
  exact ShiftFlag.spread T U hD per shift _ diff (j+p) (along p)

theorem shift_flag_apply (T : V →ₗ[ℚ] V) (U F : ℕ → Submodule ℚ V)
    {D p r : ℕ} (hD : 0 < D) (per : ∀ j, U (j+D) = U j)
    (base : F 0 ≤ ⨅ j, U j) (top : (⨆ j, U j) ≤ F r)
    (shift : ∀ j x, x ∈ U j → T x ∈ U (j+1))
    (stable : ∀ i x, x ∈ F i → T x ∈ F i)
    (drop : ∀ i, i < r → ∀ x, x ∈ F (i+1) → T (T x) - T x ∈ F i)
    (hp : 0 < p) (idem : ∀ x, T^[p] (T^[p] x) = T^[p] x)
    (x : V) (hx : x ∈ ⨆ j, U j) : T^[p] x ∈ ⨅ j, U j :=
  shift_flag T U F hD per base top shift stable drop hp idem
    (Submodule.mem_map.mpr ⟨x,hx,Module.End.pow_apply _ _ _⟩)

end NP13
