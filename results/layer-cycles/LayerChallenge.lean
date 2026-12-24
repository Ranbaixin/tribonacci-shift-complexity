module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace NP13
variable {Q B : Type} {k : ℕ}

def At (φ : Q → List Q) (h : Q → B) (n : ℕ) (x y : Q) : Prop :=
  (((fun w : List Q => w.flatMap φ)^[n]) [x]).map h =
  (((fun w : List Q => w.flatMap φ)^[n]) [y]).map h

noncomputable def R (φ : Q → List Q) (h : Q → B) : ℕ :=
  Nat.card (Set.range (At φ h))

def image (φ : Q → List Q) (n : ℕ) (w : List Q) : List Q :=
  (fun v : List Q => v.flatMap φ)^[n] w

def Tail (φ : Q → List Q) (h : Q → B) (d : ℕ) : Prop :=
  ∃ s, ∀ n, s ≤ n → At φ h n = At φ h (n+d)

def Exact (n k d : ℕ) : Prop :=
  ∃ (φ : Fin n → List (Fin n)) (h : Fin n → Bool) (z : Fin n),
    (∀ x, (φ x).length = k) ∧
    (∃ u, φ z = z :: u) ∧
    (∀ x, ∃ r, x ∈ image φ r [z]) ∧
    (h z = false ∧ ∃ x, h x = true) ∧
    (∀ p, Tail φ h p ↔ d ∣ p) ∧
    d ≤ R φ h

theorem classify [Fintype Q] (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B) :
    ∃ s d : ℕ, s ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 ∧
      0 < d ∧ R φ h = s+d ∧
      (∀ m : ℕ, (∀ q : ℕ, 0 < q → q ≤ (Fintype.card Q).choose 2 → q ∣ m) → d ∣ m) ∧
      ∀ (i e : ℕ), 0 < e → (At φ h i = At φ h (i+e) ↔ s ≤ i ∧ d ∣ e) := by sorry

theorem exact_permutation {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (σ : Equiv.Perm (Fin n)) :
    Exact (n+1) k (orderOf σ) := by sorry

namespace Paper
variable {n : ℕ}

def level (φ : Fin n → List (Fin n)) (h : Fin n → Bool)
    (r : ℕ) (x y : Fin n) : Prop :=
  List.map h ((List.flatMap φ)^[r] [x]) = List.map h ((List.flatMap φ)^[r] [y])

theorem original (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ (φ : Fin n → List (Fin n)) (h : Fin n → Bool) (z : Fin n),
      (∀ x, (φ x).length = k) ∧
      (∃ u, φ z = z :: u) ∧
      (∀ x, ∃ r : ℕ, x ∈ (List.flatMap φ)^[r] [z]) ∧
      (h z = false ∧ ∃ x, h x = true) ∧
      0 < (Finset.univ : Finset (Equiv.Perm (Fin (n-1)))).sup orderOf ∧
      (∀ p : ℕ, (∃ s : ℕ, ∀ r, s ≤ r → ∀ x y,
        level φ h r x y ↔ level φ h (r+p) x y) ↔
        (Finset.univ : Finset (Equiv.Perm (Fin (n-1)))).sup orderOf ∣ p) ∧
      (Finset.univ : Finset (Equiv.Perm (Fin (n-1)))).sup orderOf ≤
        Nat.card (Set.range (level φ h)) := by sorry

end Paper
end NP13
