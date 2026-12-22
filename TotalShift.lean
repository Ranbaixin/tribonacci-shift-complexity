module
public import Solution
public import Mathlib.Data.Fintype.EquivFin

/-! The fourth output is observed on every invalid input. Competitors need not be minimal. -/
@[expose] public section
namespace Tribonacci

structure Complete (S : Type) where
  start : S
  step : S → Bool → S
  output : S → Option Letter

def Complete.read {S : Type} (m : Complete S) (w : List Bool) : Option Letter :=
  m.output (w.foldl m.step m.start)

def ExactTotal (s n : Nat) : Prop :=
  (∃ (S : Type) (_ : Fintype S) (m : Complete S), Fintype.card S = n ∧
    ∀ w, m.read w = shiftedBy s w) ∧
  (∀ (S : Type) [Fintype S] (m : Complete S), (∀ w, m.read w = shiftedBy s w) →
    n ≤ Fintype.card S)

private theorem snoc {n} (m : Machine n) (q : Option (Fin n)) (u : List Bool) (b : Bool) :
    run m q (u ++ [b]) = (run m q u).bind (fun i => m.step i b) := by
  induction u generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem Exact.complete {s n} (h : Exact s n) : ExactTotal s (n + 1) := by
  classical
  obtain ⟨⟨p,hp⟩,lower⟩ := h
  constructor
  · let t : Complete (Option (Fin n)) :=
      ⟨some p.start, fun q b => q.bind (fun i => p.step i b), fun q => q.map p.output⟩
    refine ⟨_, inferInstance, t, by simp, ?_⟩
    intro w
    have eq (q : Option (Fin n)) : w.foldl t.step q = run p q w := by
      induction w generalizing q with
      | nil => rfl
      | cons x xs ih => exact ih _
    rw [← hp, Complete.read, eq]
    rfl
  · intro S _ t ht
    let V := {q : S // t.output q ≠ none}
    let e := Fintype.equivFin V
    let code (q : S) : Option (Fin (Fintype.card V)) :=
      if hq : t.output q ≠ none then some (e ⟨q,hq⟩) else none
    have live : t.output t.start ≠ none := by
      change t.read [] ≠ none
      rw [ht, ← hp]
      simp [observe, run]
    let m : Machine (Fintype.card V) :=
      ⟨e ⟨t.start,live⟩, fun i b => code (t.step (e.symm i).val b),
       fun i => ((t.output (e.symm i).val).getD Letter.a)⟩
    have dead (u : List Bool) (b : Bool) (hu : t.read u = none) : t.read (u ++ [b]) = none := by
      rw [ht, ← hp, observe] at hu ⊢
      rw [snoc]
      cases eq : run p (some p.start) u with
      | none => rfl
      | some i => simp [eq] at hu
    have sim (w : List Bool) : run m (some m.start) w = code (w.foldl t.step t.start) := by
      induction w using List.reverseRecOn with
      | nil => simp [run, code, live, m]
      | append_singleton u b ih =>
        rw [snoc, ih, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hu : t.output (u.foldl t.step t.start) = none
        · have hd := dead u b hu
          simp only [Complete.read, List.foldl_append, List.foldl_cons, List.foldl_nil] at hd
          simp [code, hu, hd]
        · simp [code, hu, m]
    have corr : ∀ w, observe m w = shiftedBy s w := by
      intro w
      rw [← ht, observe, sim, Complete.read]
      cases eq : t.output (w.foldl t.step t.start) <;> simp [code, eq, m]
    have lt : Fintype.card V < Fintype.card S := by
      apply Fintype.card_lt_of_injective_not_surjective (fun v : V => v.val) Subtype.val_injective
      intro sur
      obtain ⟨v,hv⟩ := sur ([true,true,true].foldl t.step t.start)
      apply v.property
      change v.val = _ at hv
      rw [hv]
      exact (ht [true,true,true]).trans (by rfl)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (lower _ m corr) lt)

theorem six_total :
    ExactTotal 33 38 ∧ ExactTotal 34 45 ∧ ExactTotal 43 56 ∧
    ExactTotal 45 56 ∧ ExactTotal 80 79 ∧ ExactTotal 82 61 :=
  ⟨Shift33.exact_count.complete, Shift34.exact_count.complete, Shift43.exact_count.complete,
    Shift45.exact_count.complete, Shift80.exact_count.complete, Shift82.exact_count.complete⟩

end Tribonacci
