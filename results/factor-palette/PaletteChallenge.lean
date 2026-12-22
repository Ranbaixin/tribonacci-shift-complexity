module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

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

namespace Many

def base (n c : ℕ) := 1 + n + n*c
def states {I : Type} [Fintype I] (p : I → ℕ) := (∑ i, p i) + 1
def row {l : ℕ} : Option (Fin l) → ℕ
  | none => 0
  | some j => j.val+1

theorem partitions {n c : ℕ} {I A : Type} [Fintype I] [DecidableEq I]
    (hn : 0 < n) (p : I → ℕ)
    (pos : ∀ i, 0 < p i)
    (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (row : Fin n → I) (j : Fin n → ℕ) (room : ∀ x, j x + 1 < p (row x))
    (inj : ∀ x y, row x = row y → j x = j y → x = y)
    (paint : Fin c → Fin n → A)
    (distinct : ∀ d x y, row x = row y → paint d x = paint d y → x = y)
    (apart : ∀ d e, (∀ x y, paint d x = paint d y ↔ paint e x = paint e y) → d = e) :
    let b := base n c
    ∃ (h : ℕ → Bool) (q : Fin (states p))
      (δ : Fin (states p) → Fin b → Fin (states p)) (τ : Fin (states p) → Bool),
      Generates h q δ τ ∧
      ∀ (m : ℕ) (s : Fin m) (f : Fin m → Col b → Option (Fin m)) (out : Fin m → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → c ≤ m := by sorry

theorem rows (l t : ℕ) (ht : 0 < t)
    (p : Option (Fin l) → ℕ) (room : ∀ i, t < p i)
    (cop : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    let n := (l+1)*t
    let b := 1+n+n*(t.factorial^l)
    let m := (∑ i, p i)+1
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin b → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (v : ℕ) (s : Fin v) (f : Fin v → Col b → Option (Fin v)) (out : Fin v → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → t.factorial^l ≤ v := by sorry

theorem palette {I : Type} [Fintype I] [DecidableEq I]
    (p t : I → ℕ) (b : ℕ)
    (hn : 0 < ∑ i, t i) (colors : ∀ i, t i ≤ b)
    (space : ∀ i, t i < p i)
    (coprime : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) :
    ∃ c : ℕ, 0 < c ∧ (∏ i, Nat.descFactorial b (t i)) ≤ c * b.factorial ∧
    let k := 1 + (∑ i, t i) + (∑ i, t i) * c
    let m := (∑ i, p i) + 1
    ∃ (h : ℕ → Bool) (start : Fin m) (step : Fin m → Fin k → Fin m) (label : Fin m → Bool),
      Generates h start step label ∧
      ∀ (v : ℕ) (init : Fin v) (read : Fin v → Col k → Option (Fin v)) (acc : Fin v → Bool),
        (∀ w, accepts init read acc w ↔ equalAt h (w.foldl extend initial)) → c ≤ v := by sorry

end Many

theorem many_factorials (l a : ℕ) (ha : 0 < a) :
    let t := l.factorial * a
    let n := (l+1)*t
    let b := 1+n+n*(t.factorial^l)
    let m := 1 + ∑ i : Option (Fin l), (1 + l.factorial * (a + Many.row i))
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin b → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (v : ℕ) (s : Fin v) (f : Fin v → Col b → Option (Fin v)) (out : Fin v → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → t.factorial^l ≤ v := by sorry

end FactorBound
