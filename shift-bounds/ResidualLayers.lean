module
public import TribonacciSpec
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Fin

/-! Distinct residuals agreeing on all longer suffixes force large finite machines. -/
@[expose] public section
namespace Tribonacci.Growth
open Letter Finset
open scoped Classical

variable {n : ℕ} (m : Machine n)
abbrev Reply := List Bool → Option Letter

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

theorem drop_two (q : Letter → Option (Fin n)) (u : List Bool)
    (diff : Function.Injective fun x => response m (q x) u)
    (same : ∀ v : List Bool, u.length < v.length → ∀ x y,
      response m (q x) v = response m (q y) v) :
    (layer m (u.length+1)).card + 2 ≤ (layer m u.length).card := by
  let k := u.length
  let h := fun x => signatureAt m k (q x)
  have inj : Function.Injective h := by
    intro x y eq
    apply diff
    simpa [h,signatureAt,restrictTo,k] using congrFun eq u
  have eq' (x : Letter) :
      restrictTo (k+1) (h c) = restrictTo (k+1) (h x) := by
    simp only [h,forget]
    funext v
    simp only [signatureAt,restrictTo]
    split
    · exact same v ‹_› c x
    · rfl
  let rest := ((layer m k).erase (h a)).erase (h b)
  have keep (y : Reply) (hy : y ∈ layer m k) (ya : y ≠ h a) (yb : y ≠ h b) : y ∈ rest :=
    mem_erase.mpr ⟨yb,mem_erase.mpr ⟨ya,hy⟩⟩
  have hc := keep (h c) (at_layer m k _) (inj.ne (by decide)) (inj.ne (by decide))
  have sub : layer m (k+1) ⊆ rest.image (restrictTo (k+1)) := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    apply mem_image.mpr
    rw [← forget]
    by_cases ha : signatureAt m k z = h a
    · refine ⟨h c,hc,?_⟩
      rw [ha,eq']
    by_cases hb : signatureAt m k z = h b
    · refine ⟨h c,hc,?_⟩
      rw [hb,eq']
    exact ⟨_,keep _ (at_layer m k z) ha hb,rfl⟩
  have h1 := card_erase_add_one (s := layer m k) (a := h a) (at_layer m k _)
  have h2 := card_erase_add_one (s := (layer m k).erase (h a)) (a := h b)
    (mem_erase.mpr ⟨inj.ne (by decide),at_layer m k _⟩)
  have h3 : (layer m (k+1)).card ≤ rest.card := (card_le_card sub).trans card_image_le
  change (layer m (k+1)).card + 2 ≤ (layer m k).card
  unfold rest at h3
  omega

theorem triple (u : List Bool) (q : Letter → Option (Fin n))
    (diff : Function.Injective fun x => response m (q x) u)
    (same : ∀ v : List Bool, u.length < v.length → ∀ x y,
      response m (q x) v = response m (q y) v) :
    (layer m (u.length+1)).card + 2*(u.length+1) ≤ (layer m 0).card := by
  induction u generalizing q with
  | nil => exact drop_two m q [] diff same
  | cons bit u ih =>
    let next := fun x => (q x).bind fun s => m.step s bit
    have h := ih next diff (fun v hv => same (bit::v) (Nat.succ_lt_succ hv))
    have d := drop_two m q (bit::u) diff same
    rw [List.length_cons] at d ⊢
    omega

theorem at_zero : (layer m 0).card ≤ n + 1 := by
  calc
    _ ≤ (univ : Finset (Option (Fin n))).card := card_image_le
    _ = _ := by simp

end Tribonacci.Growth
