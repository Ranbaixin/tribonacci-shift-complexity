module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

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

end PowerTests
end FactorBound

namespace MarkerWindows
open FactorBound FactorBound.PowerTests
variable {p k R L m : ℕ}

def g (p Q : ℕ) := p.gcd Q
def modn (p Q : ℕ) := p / g p Q
def span (p Q : ℕ) := Q / g p Q
def va (p Q : ℕ) := 2 * span p Q - 1
def vz (p Q : ℕ) := (2*Q - 2 + (g p Q - 1)) / g p Q

def total (p k : ℕ) (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | Q, 0 => modn p Q
  | Q, n+1 => min (v Q) (modn p Q - modn p (Q*k)) + total p k v (Q*k) n

def residual (k p : ℕ) (q : Query) (v : List (Col k)) :=
  equalAt (mark p) (v.foldl extend q)
def query (a b n : ℕ) : Query := ⟨fun t => if t then b else a,n⟩
def zres (k p a b : ℕ) := residual k p (query a b 0)
def atZero (p k : ℕ) (w : ℕ × ℕ) := zres k p w.1 w.2
def atFull (p k : ℕ) (w : ℕ × ℕ × {n : ℕ // p ≤ n}) :=
  residual k p (query w.1 w.2.1 w.2.2.val)
abbrev Late (p k : ℕ) := ℕ × ℕ × {n : ℕ // p ≤ k*n+1}
def later (p k : ℕ) (u : Late p k) := residual k p (query u.1 u.2.1 u.2.2.val)
def lateNumber (p k R : ℕ) := 2 * total p k (va p) k R - (if p.Coprime k then 1 else 0)
def baseline (p k R : ℕ) := total p k (vz p) 1 R ^ 2 + lateNumber p k R
def credit (p k L : ℕ) := 5*L - if k=2 ∧ 2 ∣ p then 1 else 0
def sizes (p k : ℕ) := {m : ℕ |
  ∃ (s : Fin m) (f : Fin m → Col k → Option (Fin m)) (b : Fin m → Bool),
    ∀ w, accepts s f b w ↔ equalAt (mark p) (w.foldl extend initial)}

theorem zero_size (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k^R) :
    Nat.card (Set.range (atZero p k)) = total p k (vz p) 1 R ^ 2 := by sorry

theorem full_size (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k^R) :
    Nat.card (Set.range (atFull p k)) = total p k (va p) 1 R := by sorry

theorem late_size (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k^R) :
    Nat.card (Set.range (later p k)) = lateNumber p k R := by sorry

theorem lower (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k^R)
    (l : k^L+2 ≤ p) (h : m ∈ sizes p k) :
    baseline p k R + credit p k L ≤ m := by sorry

theorem tight (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k^R) :
    IsLeast (sizes p k) (baseline p k R) ↔ p ≤ k+1 := by sorry

end MarkerWindows
