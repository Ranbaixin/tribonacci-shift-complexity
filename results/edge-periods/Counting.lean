module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Periods

@[expose] public section
namespace LengthRows

variable {X Y Z : Type} [Fintype X]

noncomputable def count (f : X → Y) : ℕ := by
  classical
  exact (Finset.univ.image f).card

theorem count_le (f : X → Y) : count f ≤ Fintype.card X := by
  classical
  exact Finset.card_image_le

theorem count_pos [Nonempty X] (f : X → Y) : 0 < count f := by
  classical
  exact Finset.card_pos.mpr (Finset.univ_nonempty.image f)

/-- Splitting even one class adds a value, provided old distinctions persist. -/
theorem count_split (f : X → Y) (g : X → Z)
    (fine : ∀ x y, g x = g y → f x = f y)
    (split : ∃ x y, f x = f y ∧ g x ≠ g y) : count f < count g := by
  classical
  obtain ⟨a,b,eq,ne⟩ := split
  let p : Z → Y := fun z => if h : ∃ x, g x = z then f h.choose else f a
  have hp (x : X) : p (g x) = f x := by
    have h : ∃ y, g y = g x := ⟨x,rfl⟩
    simp only [p, dite_eq_left h]
    exact fine _ _ h.choose_spec
  have hfg : p ∘ g = f := funext hp
  have lt : ((Finset.univ.image g).image p).card < (Finset.univ.image g).card := by
    apply lt_of_le_of_ne Finset.card_image_le
    intro heq
    apply ne
    exact Finset.card_image_iff.mp heq
      (Finset.mem_image_of_mem g (Finset.mem_univ a))
      (Finset.mem_image_of_mem g (Finset.mem_univ b)) (by rw [hp,hp,eq])
  rw [Finset.image_image, hfg] at lt
  exact lt

/-- A family of binary tests with a private separating pair for every test
    has strictly fewer tests than states. No linear algebra is required. -/
theorem private_pairs [Nonempty X] (S : Finset Y) (c : Y → X → Bool)
    (sep : ∀ w ∈ S, ∃ x y, c w x ≠ c w y ∧ ∀ v ∈ S, v ≠ w → c v x = c v y) :
    S.card < Fintype.card X := by
  classical
  let code (T : Finset Y) (x : X) := fun w => w ∈ T ∧ c w x = true
  have codeEq (T : Finset Y) (x y : X) :
      code T x = code T y ↔ ∀ v ∈ T, c v x = c v y := by
    constructor
    · intro eq v hv
      have h := congrFun eq v
      simpa [code,hv] using h
    · intro h
      funext v
      by_cases hv : v ∈ T
      · simp [code,hv,h v hv]
      · simp [code,hv]
  suffices h : ∀ T ⊆ S, T.card < count (code T) from
    lt_of_lt_of_le (h S (Finset.Subset.refl _)) (count_le _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => count_pos _
  | @insert w T hw ih =>
    intro sub
    have small : T ⊆ S := (Finset.subset_insert w T).trans sub
    obtain ⟨x,y,diff,rest⟩ := sep w (sub (Finset.mem_insert_self _ _))
    have strict : count (code T) < count (code (insert w T)) := by
      apply count_split
      · intro a b h
        exact (codeEq _ _ _).mpr fun v hv =>
          (codeEq _ _ _).mp h v (Finset.mem_insert_of_mem hv)
      · refine ⟨x,y,(codeEq _ _ _).mpr ?_,fun eq =>
          diff ((codeEq _ _ _).mp eq w (Finset.mem_insert_self _ _))⟩
        exact fun v hv => rest v (small hv) (by rintro rfl; contradiction)
    rw [Finset.card_insert_of_notMem hw]
    exact lt_of_le_of_lt (ih small) strict

/-- Once splitting stops it cannot resume. With at most m-1 classes,
    the first stationary step has index at most m-2. -/
theorem stationary {m : ℕ} (p : ℕ → Prop) (rank : ℕ → ℕ)
    (pos : 0 < rank 0) (less : ∀ n, rank n < m)
    (inc : ∀ n, ¬ p n → rank n < rank (n+1))
    (persists : ∀ i j, p i → i ≤ j → p j) : p (m-2) := by
  by_contra bad
  have low (n : ℕ) (hn : n ≤ m-2+1) : n < rank n := by
    induction n with
    | zero => exact pos
    | succ i ih =>
      have h := inc i (fun a => bad (persists _ _ a (by omega)))
      have u := ih (by omega)
      omega
  have := low _ (le_refl _)
  have := less (m-2+1)
  omega

end LengthRows
