module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace FactorBound

variable {k m : ℕ} {A : Type}
abbrev Col (k : ℕ) := (Bool → Fin k) × Fin k

structure Query where
  pos : Bool → ℕ
  len : ℕ

def initial : Query := ⟨fun _ => 0,0⟩
def extend (q : Query) (d : Col k) : Query :=
  ⟨fun b => q.pos b * k + (d.1 b).val, q.len * k + d.2.val⟩

def equalAt (h : ℕ → A) (q : Query) : Prop :=
  ∀ i < q.len, h (q.pos false + i) = h (q.pos true + i)

def appendDigit (n : ℕ) (b : Fin k) := n*k+b.val
def Generates (h : ℕ → A) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → A) : Prop :=
  ∀ w, τ (List.foldl δ q w) = h (List.foldl appendDigit 0 w)

/-- The comparing automaton may omit transitions. -/
def accepts {n : ℕ} (s : Fin n) (f : Fin n → Col k → Option (Fin n))
    (out : Fin n → Bool) (w : List (Col k)) : Prop :=
  (w.foldl (fun u c => u.bind (fun a => f a c)) (some s)).any out = true


namespace Witness

/-- Enumerate a factorial-sized family of injective maps without requiring
a cardinality theorem about permutations. -/
lemma arrangements (t : ℕ) :
    ∃ P : Fin t.factorial → Fin t → Fin t, Function.Injective P ∧
      ∀ c, Function.Injective (P c) := by
  induction t with
  | zero =>
    exact ⟨fun _ i => i, fun a b _ => Fin.ext (by
      have ha : a.val < 1 := a.isLt
      have hb : b.val < 1 := b.isLt
      omega), fun _ => Function.injective_id⟩
  | succ n ih =>
    obtain ⟨P, hi, he⟩ := ih
    let e : (Fin (n+1) × Fin n.factorial) ≃ Fin (n+1).factorial :=
      Fintype.equivFinOfCardEq (by simp [Nat.factorial_succ])
    let grow (x : Fin (n+1) × Fin n.factorial) : Fin (n+1) → Fin (n+1) :=
      Fin.cases x.1 (fun i => x.1.succAbove (P x.2 i))
    have inj : Function.Injective grow := by
      rintro ⟨a,c⟩ ⟨b,d⟩ h
      have eq : a = b := by simpa [grow] using congrFun h 0
      subst b
      have eq' : c = d := by
        apply hi
        funext i
        apply Fin.succAbove_right_injective (p := a)
        simpa only [grow, Fin.cases_succ] using congrFun h i.succ
      rw [eq']
    refine ⟨grow ∘ e.symm, inj.comp e.symm.injective, ?_⟩
    intro c
    change Function.Injective (grow (e.symm c))
    generalize e.symm c = x
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => rfl
    · intro h
      exact False.elim (Fin.succAbove_ne _ _ h.symm)
    · intro h
      exact False.elim (Fin.succAbove_ne _ _ h)
    · intro h
      exact congrArg Fin.succ (he x.2 (Fin.succAbove_right_injective (p := x.1) h))

variable {S : Type} (hk : 2 ≤ k) (start : S) (step : S → Fin k → S)

/-- State on a number, using the shortest representation. -/
def locate (x : ℕ) : S :=
  if h : x = 0 then start
  else step (locate (x/k)) ⟨x%k, Nat.mod_lt _ (by omega)⟩
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) hk

lemma locate_zero : locate hk start step 0 = start := by rw [locate, dite_eq_left rfl]

lemma locate_next (zero : step start ⟨0, by omega⟩ = start) (x : ℕ) (d : Fin k) :
    locate hk start step (x*k+d.val) = step (locate hk start step x) d := by
  rw [locate]
  split
  · rename_i eq
    have hx : x = 0 := by
      by_contra h
      have hpos := Nat.mul_pos (Nat.pos_of_ne_zero h) (show 0 < k by omega)
      omega
    have hd : d = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    rw [hx, hd, locate_zero, zero]
  · rw [Nat.mul_comm x k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt d.isLt, Nat.add_zero]
    congr 1
    exact Fin.ext (by simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt])

lemma realize (zero : step start ⟨0, by omega⟩ = start)
    (out : S → Bool) (card : S ≃ Fin m) :
    ∃ (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates (fun x => out (locate hk start step x)) q δ τ := by
  refine ⟨card start, fun s d => card (step (card.symm s) d), out ∘ card.symm, ?_⟩
  have go (w : List (Fin k)) (x : ℕ) :
      w.foldl (fun s d => card (step (card.symm s) d)) (card (locate hk start step x)) =
      card (locate hk start step (w.foldl appendDigit x)) := by
    induction w generalizing x with
    | nil => rfl
    | cons d w ih =>
      simp only [List.foldl_cons, Equiv.symm_apply_apply]
      rw [← locate_next hk start step zero]
      exact ih _
  intro w
  simpa only [locate_zero, Function.comp_apply, Equiv.symm_apply_apply] using
    congrArg (out ∘ card.symm) (go w 0)

end Witness
end FactorBound
