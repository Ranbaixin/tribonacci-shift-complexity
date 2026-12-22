module

public import Counters
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section
namespace FibShift
open Finset

def act (M : Bool → Fin 10 → Fin 10 → ℕ) (v : Fin 10 → ℕ) (w : Word) : Fin 10 → ℕ :=
  w.foldr (fun b u i => ∑ j, M b i j * u j) v

def unitV (j : Fin 10) : V := fun i => if i=j then 1 else 0

def digitM (b : Bool) (i j : Fin 10) : ℕ := advance b (unitV j) i
def terminal (j : Fin 10) : ℕ := finish (unitV j)

lemma row (b : Bool) (i : Fin 10) (v : V) :
    ∑ j, digitM b i j * v j = advance b v i := by
  cases b <;> fin_cases i <;>
    simp [digitM,advance,unitV,add_mul,Finset.sum_add_distrib]

lemma readout (v : V) : ∑ j, terminal j * v j = finish v := by
  simp [terminal,finish,unitV,add_mul,Finset.sum_add_distrib]

lemma realize (w : Word) : act digitM startV w = counters w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [counters,← ih]
    exact funext (fun i => row b i (act digitM startV w))

theorem linear_exact (w : Word) (h : OK w) :
    Exact (value w) (∑ j, terminal j * act digitM startV w j) := by
  rw [realize,readout]
  exact counters_exact w h
end FibShift

