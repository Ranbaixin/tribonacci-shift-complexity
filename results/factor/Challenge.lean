module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring



@[expose] public section
namespace FactorEquality
abbrev Column := Fin 3 → Bool

def value (track : Fin 3) : List Column → Nat
  | [] => 0
  | c :: rest => (c track).toNat * 2 ^ rest.length + value track rest

def mark (p i : Nat) : Prop := (i : ZMod p) = 0

def EqualFactors (p : Nat) (w : List Column) : Prop :=
  ∀ i, i < value 2 w → (mark p (value 0 w + i) ↔ mark p (value 1 w + i))

def residueStep (p : Nat) (q : ZMod p) (bit : Bool) : ZMod p := q * 2 + bit.toNat

def binaryValue (w : List Bool) := value 0 (w.map (fun b _ => b))

structure Machine (n : Nat) where
  start : Fin n
  step : Fin n → Column → Option (Fin n)
  final : Fin n → Bool

def run {n : Nat} (m : Machine n) (q : Option (Fin n)) : List Column → Option (Fin n)
  | [] => q
  | c :: w => run m (q.bind (fun x => m.step x c)) w

def accepts {n : Nat} (m : Machine n) (w : List Column) : Prop :=
  (run m (some m.start) w).any m.final = true

theorem p_state_input (p : Nat) [NeZero p] :
    Fintype.card (ZMod p) = p ∧ ∀ w : List Bool,
      (w.foldl (residueStep p) 0 = 0 ↔ mark p (binaryValue w)) := by sorry
theorem quadratic_lower {p n : Nat} (hp : 3 ≤ p) (odd : Odd p) (m : Machine n)
    (correct : ∀ w, accepts m w ↔ EqualFactors p w) : p^2 ≤ n := by sorry
theorem worst_case_lower (m : Nat) (hm : 3 ≤ m) :
    ∃ p, 3 ≤ p ∧ Odd p ∧ p ≤ m ∧ ∀ n (a : Machine n),
      (∀ w, accepts a w ↔ EqualFactors p w) → (m-1)^2 ≤ n := by sorry
end FactorEquality
