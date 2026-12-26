module
public import Mathlib.Data.Fintype.Option

/-! Counting reachable residual functions, not arbitrary machine states. -/
@[expose] public section
namespace PartialObservation
variable {A B : Type} (f : List A → Option B)

def Reachable (g : List A → Option B) : Prop :=
  ∃ u : List A, ∀ v, g v = f (u ++ v)

abbrev Total := {g // Reachable f g}
abbrev Live := {g // Reachable f g ∧ g [] ≠ none}

theorem one_sink (closed : ∀ u v, f u = none → f (u ++ v) = none)
    (miss : ∃ u, f u = none) [Fintype (Total f)] [Fintype (Live f)] :
    Fintype.card (Total f) = Fintype.card (Live f) + 1 := by
  obtain ⟨u, hu⟩ := miss
  let dead : Total f := ⟨fun _ => none, u, fun v => (closed u v hu).symm⟩
  let embed : Option (Live f) → Total f
    | none => dead
    | some g => ⟨g.val, g.property.1⟩
  have inj : Function.Injective embed := by
    intro a b e
    have eq := congrArg (fun r : Total f => r.val []) e
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (b.property.2 eq.symm).elim
    | some a =>
      cases b with
      | none => exact (a.property.2 eq).elim
      | some b =>
        exact congrArg some (Subtype.ext (congrArg (fun r : Total f => r.val) e))
  have sur : Function.Surjective embed := by
    intro g
    by_cases h : g.val [] = none
    · refine ⟨none, Subtype.ext ?_⟩
      obtain ⟨w, hw⟩ := g.property
      have hw0 : f w = none := by simpa using (hw []).symm.trans h
      funext v
      exact (closed w v hw0).symm.trans (hw v).symm
    · exact ⟨some ⟨g.val, g.property, h⟩, rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective embed ⟨inj, sur⟩), Fintype.card_option]

end PartialObservation
