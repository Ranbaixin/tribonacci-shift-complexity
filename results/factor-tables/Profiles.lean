module
public import Tokens
public import Mathlib.Data.Fintype.BigOperators

/-! A uniform bound on the number of factor equality responses across fixed tables. -/
@[expose] public section
namespace DiscreteTheory.Rows
universe u v w z
variable {α : Type u} {M : Type v} {J : Type w} {I : Type z}

def separated (W : J → M → Int → α) (Q : J → Int) (R : I → Record M) : Prop :=
  ∀ a b, (∀ j x y t, 0 ≤ x → x < Q j → 0 ≤ y → y < Q j → 0 ≤ t → t < Q j →
    (answer (W j) (Q j) (R a) x y t ↔ answer (W j) (Q j) (R b) x y t)) → a = b

theorem response_bound [Fintype M] [Fintype J] [Fintype I] (W : J → M → Int → α)
    (Q : J → Int) (pos : ∀ j, 0 < Q j) (R : I → Record M) (h : separated W Q R) :
    Fintype.card I ≤ 6*(Fintype.card M)^14 +
      (Fintype.card M)^28 * (2+4*(Fintype.card M)^2)^(Fintype.card J) := by
  classical
  choose key hk using fun i => exists_key W Q pos (R i)
  have inj : Function.Injective key := by
    intro a b eq
    have t := hk a
    rw [eq] at t
    apply h
    intro j x y r xl xu yl yu rl ru
    exact ⟨transfer pos t (hk b) j x y r xl xu yl yu rl ru,
      transfer pos (hk b) t j x y r xl xu yl yu rl ru⟩
  have c : Fintype.card (Mark M) = 2+4*(Fintype.card M)^2 := by
    simp [Mark,Fintype.card_sum,Fintype.card_prod,pow_two,
          Nat.mul_assoc,Nat.mul_comm]
  have bound := Fintype.card_le_of_injective key inj
  unfold Descriptor at bound
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,c] at bound
  simpa only [←Nat.pow_add] using bound

end DiscreteTheory.Rows
