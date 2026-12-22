module
public import ShiftCut
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section
namespace Tribonacci.Canonical
open Letter Growth

theorem step3 (k : ℕ) :
    block (k+3) a = (block (k+2) a ++ block (k+1) a) ++ block k a := by
  simp [block, subst]

theorem wt (k : ℕ) : weight (k+3) = weight (k+2) + weight (k+1) + weight k := by
  unfold weight
  rw [step3, List.length_append, List.length_append]

theorem pos (k : ℕ) : 0 < weight k := block_pos k a

theorem mono {i j : ℕ} (h : i ≤ j) : weight i ≤ weight j :=
  (prefix_depth h).length_le

def last (i : ℕ) := letterAt (weight i - 1)

theorem inside (k i : ℕ) {x y : List Letter} (h : block k a = x ++ block i a ++ y)
    (n : ℕ) (hn : n < weight i) : letterAt (x.length+n) = letterAt n := by
  have h' : n < (block i a).length := hn
  have lo : x.length+n < (x ++ block i a).length := by simp [h']
  have hi : x.length+n < (block k a).length := by rw [h,List.length_append]; omega
  rw [stable hi,h,List.getElem?_append_left lo,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,stable h']

theorem peel (k t : ℕ) (ht : 0 < t) (h : t ≤ weight k) :
    letterAt (weight (k+1) + t - 1) = letterAt (t-1) := by
  have e : block (k+2) a = (block (k+1) a ++ block k a) ++ block k c := by
    simp [block,subst]
  rw [show weight (k+1)+t-1 = weight (k+1)+(t-1) by omega]
  exact inside _ _ e _ (by omega)

theorem peel2 (k t : ℕ) (ht : 0 < t) (h : t ≤ weight k) :
    letterAt (weight (k+2) + weight (k+1) + t - 1) = letterAt (t-1) := by
  have e : block (k+3) a = (block (k+2) a ++ block (k+1) a) ++ block k a ++ [] := by
    rw [List.append_nil, step3]
  have e' := inside _ _ e (t-1) (by omega)
  rw [List.length_append] at e'
  rw [show weight (k+2)+weight (k+1)+t-1 = weight (k+2)+weight (k+1)+(t-1) by omega]
  exact e'

theorem cycle (k : ℕ) : last (k+3) = last k := by
  unfold last
  rw [wt,peel2 k _ (pos k) le_rfl]

theorem end_value (i : ℕ) : last i = some (turn i a) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 | 1 | 2 => rfl
    | k+3 => rw [cycle, ih k (by omega)]; rfl

theorem twice (k : ℕ) : weight (k+3) + weight (k+3) = weight (k+4) + weight k := by
  have := wt k
  have aux : weight (k+4) = weight (k+3)+weight (k+2)+weight (k+1) := wt (k+1)
  omega

def P (k j : ℕ) := letterAt (weight j + weight (k+3) - 1)
def Q (k j : ℕ) := letterAt (weight (j+1) + weight j + weight (k+3) - 1)

theorem Pedge (k : ℕ) : P k (k+2) = last (k+2) := by
  unfold P
  rw [Nat.add_comm,peel (k+2) _ (pos _) le_rfl]
  rfl

theorem Ptail (k j : ℕ) (h : k+3 ≤ j) : P k j = last k := by
  unfold P
  rcases h.eq_or_lt with rfl|lt
  · rw [twice,peel (k+3) _ (pos _) (mono (by omega))]
    rfl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [peel i _ (pos _) (mono (by omega))]
  exact cycle k

theorem Qedge (k : ℕ) : Q k (k+1) = last (k+1) := by
  rw [← cycle (k+1)]
  unfold Q last
  congr 1
  rw [wt (k+1)]
  change weight (k+2)+weight (k+1)+weight (k+3)-1 = weight (k+3)+weight (k+2)+weight (k+1)-1
  omega

theorem Qtail (k j : ℕ) (h : k+2 ≤ j) : Q k j = last k := by
  unfold Q
  by_cases a : j = k+2
  · subst j
    rw [show weight (k+3)+weight (k+2)+weight (k+3) =
         weight (k+4)+(weight (k+2)+weight k) by have := twice k; omega]
    rw [peel (k+3) _ (by have := pos k; omega) (by have := wt k; omega),
        peel (k+1) _ (pos k) (mono (by omega))]
    rfl
  by_cases b : j = k+3
  · subst j
    have eq : weight (k+4)+weight (k+3)+weight (k+3) =
         weight (k+5)+(weight (k+1)+weight k) := by
      have := twice k
      have aux : weight (k+4)+weight (k+4) = weight (k+5)+weight (k+1) := twice (k+1)
      omega
    rw [eq,peel (k+4) _ (by have := pos k; omega)
      (by have := wt k; have := mono (show k+3 ≤ k+4 by omega); omega),
      peel k _ (pos k) le_rfl]
    rfl
  by_cases d : j = k+4
  · subst j
    rw [← wt (k+3)]
    exact (cycle (k+3)).trans (cycle k)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [peel2 i _ (pos _) (mono (by omega))]
  exact cycle k
def zeros (i : ℕ) := List.replicate i false

theorem zz (i t : ℕ) : zeros i ++ zeros t = zeros (i+t) := by
  simp only [zeros,List.replicate_add]

theorem zv (i : ℕ) : value (zeros i) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [zeros,List.replicate_succ,value] using ih

theorem zl (i : ℕ) (x : Letter) : legal x (zeros i) = true := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => simpa [zeros,List.replicate_succ,legal] using ih a

def CanonicalOK {n : ℕ} (M : Machine n) (s : ℕ) : Prop :=
  ∀ w, legal a w = true → (w = [] ∨ w.head? = some true) →
    observe M w = letterAt (value w + s)

def p (j : ℕ) := true :: zeros j
def q (j : ℕ) := true :: true :: zeros j

variable {k n : ℕ} {M : Machine n}

theorem answerP (ok : CanonicalOK M (weight (k+3)-1)) (j t : ℕ) :
    observe M (p j ++ zeros t) = P k (j+t) := by
  simp only [p,List.cons_append,zz]
  rw [ok (true :: zeros (j+t)) (zl _ b) (.inr rfl)]
  simp only [value,zv, ite_true, Nat.add_zero, show ∀ i, (zeros i).length = i by simp [zeros]]
  unfold P
  congr 1
  have := pos (k+3)
  omega

theorem answerQ (ok : CanonicalOK M (weight (k+3)-1)) (j t : ℕ) :
    observe M (q j ++ zeros t) = Q k (j+t) := by
  simp only [q,List.cons_append,zz]
  rw [ok (true :: true :: zeros (j+t)) (zl _ c) (.inr rfl)]
  simp only [value,zv, ite_true, Nat.add_zero,List.length_cons, show ∀ i, (zeros i).length = i by simp [zeros]]
  unfold Q
  congr 1
  have := pos (k+3)
  omega
theorem distinct (i : ℕ) :
    last (i+2) ≠ last i ∧ last (i+1) ≠ last i ∧ last (i+2) ≠ last (i+1) := by
  simp only [end_value, turn, rotate, ne_eq, Option.some.injEq, (turn_inj i).eq_iff]
  decide

theorem sepP {i j : ℕ} (lt : i < j) (hj : j ≤ k+3)
    (h : ∀ t, P k (i+t) = P k (j+t)) : False := by
  have e := h (k+2-i)
  rw [show i+(k+2-i)=k+2 by omega,Pedge,Ptail k _ (by omega)] at e
  exact (distinct k).1 e

theorem sepQ {i j : ℕ} (lt : i < j) (hj : j ≤ k+1)
    (h : ∀ t, Q k (i+t) = Q k (j+t)) : False := by
  have e := h (k+1-i)
  rw [show i+(k+1-i)=k+1 by omega,Qedge,Qtail k _ (by omega)] at e
  exact (distinct k).2.1 e

theorem sepPQ (i j : ℕ) (hj : j ≤ k+1)
    (h : ∀ t, P k (i+t) = Q k (j+t)) : False := by
  rcases lt_trichotomy i (j+1) with lo|eq|hi
  · have e := h (k+2-i)
    rw [show i+(k+2-i)=k+2 by omega,Pedge,Qtail k _ (by omega)] at e
    exact (distinct k).1 e
  · have e := h (k+1-j)
    rw [show i+(k+1-j)=k+2 by omega,show j+(k+1-j)=k+1 by omega,Pedge,Qedge] at e
    exact (distinct k).2.2 e
  · have e := h (k+1-j)
    rw [show j+(k+1-j)=k+1 by omega,Qedge,Ptail k _ (by omega)] at e
    exact (distinct k).2.1 e.symm

theorem join (M : Machine n) (u v : List Bool) (s : Option (Fin n)) :
    run M s (u ++ v) = run M (run M s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _
def input (k : ℕ) : Fin (k+4) ⊕ Fin (k+2) → List Bool
  | .inl i => p i.val
  | .inr i => q i.val

theorem live (ok : CanonicalOK M (weight (k+3)-1)) (z : Fin (k+4) ⊕ Fin (k+2)) :
    ∃ i, run M (some M.start) (input k z) = some i := by
  have leg : legal a (input k z) = true := by
    cases z with
    | inl i => exact zl i.val b
    | inr i => exact zl i.val c
  have h := ok _ leg (.inr (by cases z <;> rfl))
  unfold observe at h
  generalize value (input k z) + (weight (k+3)-1) = j at h
  rw [stable (show j < (block (j+1) a).length by have := grow (j+1); omega),
    List.getElem?_eq_getElem (by have := grow (j+1); omega)] at h
  cases eq : run M (some M.start) (input k z) with
  | none => rw [eq] at h; contradiction
  | some x => exact ⟨x,rfl⟩

theorem lower (m : ℕ) (hm : 3 ≤ m) (n : ℕ) (M : Machine n)
    (ok : CanonicalOK M (weight m - 1)) : 2*m ≤ n := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  choose f hf using live ok
  have inj : Function.Injective f := by
    intro x y eq
    have same (t : ℕ) : observe M (input k x ++ zeros t) = observe M (input k y ++ zeros t) := by
      unfold observe
      rw [join,join,hf,hf,eq]
    cases x <;> cases y <;> simp only [input, answerP ok, answerQ ok] at same
    · rename_i i j
      rcases lt_trichotomy i.val j.val with lt|e|gt
      · exact (sepP lt (by omega) same).elim
      · rw [Fin.ext e]
      · exact (sepP gt (by omega) (fun t => (same t).symm)).elim
    · exact (sepPQ _ _ (by omega) same).elim
    · exact (sepPQ _ _ (by omega) (fun t => (same t).symm)).elim
    · rename_i i j
      rcases lt_trichotomy i.val j.val with lt|e|gt
      · exact (sepQ lt (by omega) same).elim
      · rw [Fin.ext e]
      · exact (sepQ gt (by omega) (fun t => (same t).symm)).elim
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at count
  omega
end Tribonacci.Canonical
