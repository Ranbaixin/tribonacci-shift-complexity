module
public import Mathlib.Data.Fintype.Option

/- Comparator input only. No machine definitions or implementation imports. -/
@[expose] public section
namespace PartialObservation
variable {A B : Type} (f : List A → Option B)

def Reachable (g : List A → Option B) : Prop :=
  ∃ u : List A, ∀ v, g v = f (u ++ v)

abbrev Total := {g // Reachable f g}
abbrev Live := {g // Reachable f g ∧ g [] ≠ none}

theorem one_sink (closed : ∀ u v, f u = none → f (u ++ v) = none)
    (miss : ∃ u, f u = none) [Fintype (Total f)] [Fintype (Live f)] :
    Fintype.card (Total f) = Fintype.card (Live f) + 1 := by sorry

end PartialObservation
