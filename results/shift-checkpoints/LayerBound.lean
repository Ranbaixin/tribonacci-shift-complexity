module
public import MultinacciSpec
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Fin

/-! Distinct residuals agreeing on all longer suffixes force large finite machines. -/
@[expose] public section
namespace Multinacci
open Finset
open scoped Classical

variable {n : ℕ} (m : Machine n)
abbrev Reply := List Bool → Option ℕ

def response (q : Option (Fin n)) (w : List Bool) :=
  (run m q w).map m.output

def restrictTo (k : ℕ) (f : Reply) : Reply := fun w =>
  if k ≤ w.length then f w else none

def signatureAt (k : ℕ) (q : Option (Fin n)) := restrictTo k (response m q)

noncomputable def layer (k : ℕ) : Finset Reply := univ.image (signatureAt m k)

theorem at_layer (k : ℕ) (q : Option (Fin n)) : signatureAt m k q ∈ layer m k :=
  mem_image.mpr ⟨q,mem_univ _,rfl⟩

theorem forget (k : ℕ) (q : Option (Fin n)) :
    restrictTo (k+1) (signatureAt m k q) = signatureAt m (k+1) q := by
  funext w
  simp only [restrictTo,signatureAt]
  split_ifs <;> first | rfl | omega

variable {d : ℕ}

theorem drop_many (hd : 2 ≤ d) (q : Fin d → Option (Fin n)) (u : List Bool)
    (diff : Function.Injective fun x => response m (q x) u)
    (same : ∀ v : List Bool, u.length < v.length → ∀ x y,
      response m (q x) v = response m (q y) v) :
    (layer m (u.length+1)).card + (d-1) ≤ (layer m u.length).card := by
  let k := u.length
  let h := fun x => signatureAt m k (q x)
  let first : Fin d := ⟨0,by omega⟩
  have inj : Function.Injective h := by
    intro x y eq
    apply diff
    simpa [h,signatureAt,restrictTo,k] using congrFun eq u
  let marked := univ.image h
  have sz : marked.card=d := by rw [show marked=univ.image h from rfl,
    card_image_of_injective _ inj]; simp
  have inc : marked ⊆ layer m k := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact at_layer m k _
  let rest := layer m k \ marked
  let start := restrictTo (k+1) (h first)
  have cover : layer m (k+1) ⊆ insert start (rest.image (restrictTo (k+1))) := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    rw [← forget,mem_insert]
    by_cases hz : signatureAt m k z ∈ marked
    · left
      obtain ⟨x,_,eq⟩ := mem_image.mp hz
      rw [← eq]
      simp only [start,h,forget]
      funext v
      simp only [signatureAt,restrictTo]
      split
      · exact same v ‹_› x first
      · rfl
    right
    exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨at_layer m k _,hz⟩,rfl⟩
  have a := (card_le_card cover).trans (card_insert_le _ _)
  have b : (rest.image (restrictTo (k+1))).card ≤ rest.card := card_image_le
  have c : rest.card + marked.card = (layer m k).card := card_sdiff_add_card_eq_card inc
  change (layer m (k+1)).card + (d-1) ≤ (layer m k).card
  omega

theorem many (hd : 2 ≤ d) (u : List Bool) (q : Fin d → Option (Fin n))
    (diff : Function.Injective fun x => response m (q x) u)
    (same : ∀ v : List Bool, u.length < v.length → ∀ x y,
      response m (q x) v = response m (q y) v) :
    (layer m (u.length+1)).card + (d-1)*(u.length+1) ≤ (layer m 0).card := by
  induction u generalizing q with
  | nil => simpa using drop_many m hd q [] diff same
  | cons bit u ih =>
    let next := fun x => (q x).bind fun s => m.step s bit
    have h := ih next diff (fun v hv => same (bit::v) (Nat.succ_lt_succ hv))
    have d' := drop_many m hd q (bit::u) diff same
    rw [List.length_cons] at d' ⊢
    rw [Nat.mul_succ]
    omega

theorem at_zero : (layer m 0).card ≤ n + 1 := by
  calc
    _ ≤ (univ : Finset (Option (Fin n))).card := card_image_le
    _ = _ := by simp

end Multinacci
