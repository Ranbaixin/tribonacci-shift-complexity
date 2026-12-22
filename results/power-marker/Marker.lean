module

public import FactorialInput

@[expose] public section
namespace FactorBound.PowerTests

def clear (L a n x : ℕ) : Prop :=
  (x = 0 ∧ a % L ≠ 0 ∧ a % L + n ≤ L) ∨ (x = 1 ∧ a % L + n < L)

def acceptsAt (L a b n x y : ℕ) : Prop :=
  (x = y ∧ a % L = b % L) ∨ (clear L a n x ∧ clear L b n y)

/-- Chosen levels and offsets for the quartic family. The first level
admits g strictly below tau-1 and two independent endpoints at or above tau. -/
abbrev Code (s : ℕ) :=
  Σ u : Fin s, Fin (u.val-1) × Fin (s-u.val) × Fin (s-u.val)

variable {s : ℕ}

def g (w : Code s) : ℕ := w.2.1.val
def tau (w : Code s) : ℕ := w.1.val
def A (w : Code s) : ℕ := tau w + w.2.2.1.val
def B (w : Code s) : ℕ := tau w + w.2.2.2.val

def n (k : ℕ) (w : Code s) : ℕ := k^(tau w-1) + k^(g w)
def a (k : ℕ) (w : Code s) : ℕ := k^(A w)
def b (k : ℕ) (w : Code s) : ℕ := k^(B w) - n k w

abbrev test (k : ℕ) (w : Code s) (l x y : ℕ) : Prop :=
  acceptsAt (k^l) (a k w) (b k w) (n k w) x y

end FactorBound.PowerTests
