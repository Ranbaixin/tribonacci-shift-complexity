module
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Module.Submodule.Map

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
    T^[a] x ∈ ⨅ j, U j := by sorry

end NP13
