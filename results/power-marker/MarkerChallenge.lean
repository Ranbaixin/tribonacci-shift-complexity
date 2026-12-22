module
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Fintype.Pi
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

namespace PowerTests

def mark (p a : ℕ) : Bool := decide (p ∣ a)

variable {k : ℕ} (hk : 2 ≤ k)

include hk in
/-- Minimal generator size in base k for the characteristic word of multiples of k^s. -/
theorem generator_minimum (s : ℕ) :
    IsLeast {m : ℕ | ∃ (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
           Generates (mark (k^s)) q δ τ} (s+1) := by sorry

/-- Lower bound on the number of states in any partial deterministic comparator. -/
theorem quartic (k s : ℕ) (hk : 2 ≤ k)
    (r : ℕ) (q : Fin r) (f : Fin r → Col k → Option (Fin r)) (out : Fin r → Bool)
    (correct : ∀ w, accepts q f out w ↔ equalAt (mark (k^s)) (w.foldl extend initial)) :
    s*(s-1)^2*(s-2) ≤ 6*r := by sorry

/-- A total deterministic comparator of quartic size. -/
theorem upper (k s : ℕ) (hk : 2 ≤ k) :
    let N := 8192 * (s+1)^4
    ∃ (start : Fin N) (step : Fin N → Col k → Fin N) (out : Fin N → Bool),
      ∀ w : List (Col k), out (w.foldl step start) = true ↔
        equalAt (mark (k^s)) (w.foldl extend initial) := by sorry

end PowerTests

namespace Live
variable {k n p : ℕ} {A : Type} (hk : 2 ≤ k)

include hk in
/-- For a purely periodic word, undefined transitions can be filled without
changing the state set or any existing transition or output. -/
theorem totalize (h : ℕ → A) (hp : 0 < p) (per : ∀ i, h (i+p) = h i)
    (start : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool)
    (correct : ∀ w, accepts start f out w ↔ equalAt h (w.foldl extend initial)) :
    ∃ g : Fin n → Col k → Fin n,
      (∀ u d z, f u d = some z → g u d = z) ∧
      ∀ w : List (Col k), out (w.foldl g start) = true ↔ equalAt h (w.foldl extend initial) := by sorry

end Live
end FactorBound
