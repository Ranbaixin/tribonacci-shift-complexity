module
public import CanonicalPoint

/-! Refining responses with suffixes that are legal from every incoming phase.
Only actual machine states contribute to the layer cardinalities. -/
@[expose] public section
namespace Multinacci.CanonicalPoint
open Finset
open scoped Classical
noncomputable section

variable {d n : ℕ} (m : Machine n)

/-- A test is safe at every boundary. The empty test and every legal test
starting in zero have this property, even with no bound on the incoming phase. -/
def safe (d : ℕ) (w : List Bool) := ∀ a, legal d a w = true

def guarded (d k : ℕ) (q : Fin n) : Reply := fun v =>
  if k ≤ v.length ∧ safe d v then response m (some q) v else none

def guardedLayer (d k : ℕ) : Finset Reply := univ.image (guarded m d k)

theorem guarded_mem (d k : ℕ) (q : Fin n) :
    guarded m d k q ∈ guardedLayer m d k :=
  mem_image.mpr ⟨q,mem_univ _,rfl⟩

theorem hide (d k : ℕ) (q : Fin n) :
    restrictTo (k+1) (guarded m d k q) = guarded m d (k+1) q := by
  funext v
  by_cases h : safe d v
  · simp only [restrictTo,guarded,h,and_true]
    split_ifs <;> first | rfl | omega
  · simp [restrictTo,guarded,h]

theorem guarded_mono (d k : ℕ) :
    (guardedLayer m d (k+1)).card ≤ (guardedLayer m d k).card := by
  have sub : guardedLayer m d (k+1) ⊆ (guardedLayer m d k).image (restrictTo (k+1)) := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_, guarded_mem m d k z, hide m d k z⟩
  exact (card_le_card sub).trans card_image_le

/-- A safe test separating d defined states that agree on all longer safe tests
raises the number of distinguishable classes by at least d-1. -/
theorem guarded_drop (hd : 2 ≤ d) (u : List Bool) (good : safe d u)
    (q : Fin d → Option (Fin n))
    (live : ∀ x, response m (q x) u ≠ none)
    (diff : Function.Injective fun x => response m (q x) u)
    (same : ∀ v : List Bool, u.length < v.length → safe d v → ∀ x y,
        response m (q x) v = response m (q y) v) :
    (guardedLayer m d (u.length+1)).card + (d-1) ≤ (guardedLayer m d u.length).card := by
  let p := fun x => (q x).getD m.start
  have eq (x) : some (p x) = q x := by
    unfold p
    cases he : q x with
    | some z => rfl
    | none =>
      have hh := live x
      rw [he, response, dead] at hh
      exact (hh rfl).elim
  let k := u.length
  let h := fun x => guarded m d k (p x)
  let first : Fin d := ⟨0,by omega⟩
  have inj : Function.Injective h := by
    intro x y e
    apply diff
    simpa [h,guarded,k,good,eq] using congrFun e u
  let marked := univ.image h
  have sz : marked.card = d := by
    rw [show marked = univ.image h from rfl,card_image_of_injective _ inj]
    simp
  have inc : marked ⊆ guardedLayer m d k := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact guarded_mem m d k _
  let rest := guardedLayer m d k \ marked
  let start := restrictTo (k+1) (h first)
  have cover : guardedLayer m d (k+1) ⊆ insert start (rest.image (restrictTo (k+1))) := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    rw [← hide,mem_insert]
    by_cases hz : guarded m d k z ∈ marked
    · left
      obtain ⟨x,_,e⟩ := mem_image.mp hz
      rw [← e]
      simp only [start,h,hide]
      funext v
      simp only [guarded,eq]
      split
      next hv => exact same v hv.1 hv.2 x first
      · rfl
    exact Or.inr (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨guarded_mem m d k z,hz⟩,rfl⟩)
  have a := (card_le_card cover).trans (card_insert_le _ _)
  have b : (rest.image (restrictTo (k+1))).card ≤ rest.card := card_image_le
  have c : rest.card + marked.card = (guardedLayer m d k).card := card_sdiff_add_card_eq_card inc
  change (guardedLayer m d (k+1)).card + (d-1) ≤ (guardedLayer m d k).card
  omega

/-- Follow a distinguishing suffix while retaining the legality phase of
the already consumed prefix. Each zero and the final empty test contribute. -/
theorem guarded_many (hd : 2 ≤ d) (u : List Bool) (a : ℕ) (leg : legal d a u = true)
    (q : Fin d → Option (Fin n))
    (live : ∀ x, response m (q x) u ≠ none)
    (diff : Function.Injective fun x => response m (q x) u)
    (same : ∀ v : List Bool, u.length < v.length → legal d a v = true → ∀ x y,
        response m (q x) v = response m (q y) v) :
    (guardedLayer m d (u.length+1)).card + (d-1)*(u.count false + 1) ≤
      (guardedLayer m d 0).card := by
  induction u generalizing a q with
  | nil =>
    have h := guarded_drop m hd [] (fun _ => rfl) q live diff
      (fun v hv good => same v hv (good a))
    simpa using h
  | cons bit u ih =>
    let next := fun x => (q x).bind fun z => m.step z bit
    cases bit with
    | false =>
      have h := ih 0 leg next live diff
        (fun v hv valid => same (false::v) (Nat.succ_lt_succ hv) valid)
      have g := guarded_drop m hd (false::u) (fun _ => leg) q live diff
        (fun v hv valid => same v hv (valid a))
      simp only [List.length_cons] at g ⊢
      rw [List.count_cons_self,Nat.mul_succ (d-1) (u.count false + 1)]
      omega
    | true =>
      have lt : a + 1 < d := by
        by_contra bad
        simp [legal,bad] at leg
      have rem : legal d (a+1) u = true := by simpa [legal,lt] using leg
      have h := ih (a+1) rem next live diff
        (fun v hv valid => same (true::v) (Nat.succ_lt_succ hv) (by simp [legal,lt,valid]))
      have g := guarded_mono m d (u.length+1)
      simp only [List.length_cons]
      have nr : (true::u).count false = u.count false := by simp
      rw [nr]
      omega

/-- The baseline class is nonempty because the initial state exists. -/
theorem guarded_bound (hd : 2 ≤ d) (u : List Bool) (leg : legal d 0 u = true)
    (q : Fin d → Option (Fin n))
    (live : ∀ x, response m (q x) u ≠ none)
    (diff : Function.Injective fun x => response m (q x) u)
    (same : ∀ v : List Bool, u.length < v.length → legal d 0 v = true → ∀ x y,
        response m (q x) v = response m (q y) v) :
    1+(d-1)*(u.count false + 1) ≤ n := by
  have h := guarded_many m hd u 0 leg q live diff same
  have lo : 0 < (guardedLayer m d (u.length+1)).card :=
    card_pos.mpr ⟨_,guarded_mem m d _ m.start⟩
  have hi : (guardedLayer m d 0).card ≤ n := by
    calc
      _ ≤ (univ : Finset (Fin n)).card := card_image_le
      _ = n := by simp
  omega

end
end Multinacci.CanonicalPoint
