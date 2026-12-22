module
public import MultinacciSpec
@[expose] public section
namespace Multinacci.Late

def phase : ℕ → List Bool → ℕ
  | x, [] => x
  | _, false :: p => phase 0 p
  | x, true :: p => phase (x+1) p

theorem cutoff (d s j : ℕ) (hd : 2 ≤ d) (lo : cut d j < s) (hi : s ≤ cut d (j+1)) :
    (∀ p q u : List Bool, legal d 0 p = true → legal d 0 q = true →
      phase 0 p = phase 0 q → j < u.length →
      shiftedBy d s (p++u) = shiftedBy d s (q++u)) ∧
    (∃ p q u : List Bool, legal d 0 p = true ∧ legal d 0 q = true ∧
      phase 0 p = phase 0 q ∧ u.length = j ∧
      shiftedBy d s (p++u) ≠ shiftedBy d s (q++u)) := by sorry

end Multinacci.Late
