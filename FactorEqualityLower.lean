module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-! A quadratic lower bound for equality of factors of binary automatic sequences.
A three-track input is most-significant-digit first and may have leading zeroes. -/

@[expose] public section
namespace FactorEquality

abbrev Column := Fin 3 → Bool

def value (track : Fin 3) : List Column → Nat
  | [] => 0
  | c :: rest => (c track).toNat * 2 ^ rest.length + value track rest

private theorem value_append (t : Fin 3) (u v : List Column) :
    value t (u ++ v) = value t u * 2 ^ v.length + value t v := by
  induction u with
  | nil => simp [value]
  | cons c u ih => simp [value, ih, pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private def pack : Nat → (Fin 3 → Nat) → List Column
  | 0, _ => []
  | k+1, f => pack k (fun t => f t / 2) ++ [fun t => decide (f t % 2 = 1)]

@[simp] private theorem pack_length (k : Nat) (f : Fin 3 → Nat) : (pack k f).length = k := by
  induction k generalizing f <;> simp [pack, *]

private theorem value_pack (k : Nat) (f : Fin 3 → Nat) (t : Fin 3) (ht : f t < 2^k) :
    value t (pack k f) = f t := by
  induction k generalizing f with
  | zero => simp [pack, value]; symm; simpa using ht
  | succ k ih =>
    have h' : f t / 2 < 2^k := by rw [pow_succ] at ht; omega
    rw [pack, value_append, ih (fun j => f j / 2) h']
    by_cases h : f t % 2 = 1 <;> simp [value, h] <;> omega

private def triple (x y n : Nat) (t : Fin 3) := if t = 0 then x else if t = 1 then y else n

/-- The mark is 1 at multiples of p and 0 elsewhere. -/
def mark (p i : Nat) : Prop := (i : ZMod p) = 0

/-- The length track is the number of symbols in each of the two factors. -/
def EqualFactors (p : Nat) (w : List Column) : Prop :=
  ∀ i, i < value 2 w → (mark p (value 0 w + i) ↔ mark p (value 1 w + i))

/-- A p-state residue machine reads the characteristic sequence of multiples of p. -/
def residueStep (p : Nat) (q : ZMod p) (bit : Bool) : ZMod p := q * 2 + bit.toNat

theorem residue_machine (p : Nat) (t : Fin 3) (w : List Column) (q : ZMod p) :
    w.foldl (fun r c => residueStep p r (c t)) q = q * 2 ^ w.length + value t w := by
  induction w generalizing q with
  | nil => simp [value]
  | cons c w ih =>
    rw [List.foldl_cons, ih]
    simp only [residueStep, List.length_cons, pow_succ, value,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- The value of a binary input, with leading zeroes and the empty word allowed. -/
def binaryValue (w : List Bool) := value 0 (w.map (fun b _ => b))

theorem p_state_input (p : Nat) [NeZero p] :
    Fintype.card (ZMod p) = p ∧ ∀ w : List Bool,
      (w.foldl (residueStep p) 0 = 0 ↔ mark p (binaryValue w)) := by
  refine ⟨ZMod.card p, fun w => ?_⟩
  have h : w.foldl (residueStep p) 0 = (binaryValue w : ZMod p) := by
    simpa [binaryValue, List.foldl_map] using (residue_machine p 0 (w.map fun b _ => b) 0)
  rw [h]
  rfl

structure Machine (n : Nat) where
  start : Fin n
  step : Fin n → Column → Option (Fin n)
  final : Fin n → Bool

def run {n : Nat} (m : Machine n) (q : Option (Fin n)) : List Column → Option (Fin n)
  | [] => q
  | c :: w => run m (q.bind (fun x => m.step x c)) w

def accepts {n : Nat} (m : Machine n) (w : List Column) : Prop :=
  (run m (some m.start) w).any m.final = true

private theorem run_append {n : Nat} (m : Machine n) (q) (u v : List Column) :
    run m q (u ++ v) = run m (run m q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons c u ih => exact ih _

private def pairWord {p : Nat} (x y : ZMod p) := pack p (triple x.val y.val 0)
private def probe {p : Nat} (x y : ZMod p) := pack p (triple x.val y.val 1)

private theorem fits {p : Nat} [NeZero p] (x : ZMod p) : x.val < 2^p :=
  x.val_lt.trans (Nat.lt_two_pow_self (n := p))

private theorem zero_length {p : Nat} (x y : ZMod p) : EqualFactors p (pairWord x y) := by
  have hz : value 2 (pairWord x y) = 0 := value_pack p _ 2 (by simp [triple])
  intro i hi
  omega

private theorem probe_test {p : Nat} [NeZero p] (hp : 3 ≤ p) (a b u v : ZMod p) :
    EqualFactors p (pairWord a b ++ probe u v) ↔
      ((a * (2:ZMod p)^p + u = 0) ↔ (b * (2:ZMod p)^p + v = 0)) := by
  have h1 : 1 < 2^p := by have := Nat.lt_two_pow_self (n := p); omega
  have combine (t : Fin 3) (ha : triple a.val b.val 0 t < 2^p)
      (hu : triple u.val v.val 1 t < 2^p) :
      value t (pairWord a b ++ probe u v) = triple a.val b.val 0 t * 2^p + triple u.val v.val 1 t := by
    simp [pairWord, probe, value_append, value_pack _ _ _ ha, value_pack _ _ _ hu]
  have hx := combine 0 (by simpa [triple] using fits a) (by simpa [triple] using fits u)
  have hy := combine 1 (by simpa [triple] using fits b) (by simpa [triple] using fits v)
  have hz := combine 2 (by simp [triple]) (by simpa [triple] using h1)
  simp [triple] at hx hy hz
  simp [EqualFactors, hx, hy, hz, mark]

private theorem avoid {p : Nat} [NeZero p] (hp : 3 ≤ p) (a b : ZMod p) :
    ∃ z : ZMod p, z ≠ a ∧ z ≠ b := by
  classical
  by_contra! hn
  have hs : (Finset.univ : Finset (ZMod p)) ⊆ {a,b} := by
    intro z _
    by_cases ha : z = a
    · simp [ha]
    · simp [hn z ha]
  have hc := Finset.card_le_card hs
  have hb := Finset.card_le_two (a := a) (b := b)
  rw [Finset.card_univ, ZMod.card] at hc
  omega

private theorem first_unique {p : Nat} [NeZero p] (hp : 3 ≤ p) (a b c d : ZMod p)
    (h : ∀ u v, ((a+u = 0) ↔ (b+v = 0)) ↔ ((c+u = 0) ↔ (d+v = 0))) : a = c := by
  by_contra hn
  obtain ⟨v,hb,hd⟩ := avoid hp (-b) (-d)
  have hbn : b+v ≠ 0 := fun e => hb (eq_neg_of_add_eq_zero_right e)
  have hdn : d+v ≠ 0 := fun e => hd (eq_neg_of_add_eq_zero_right e)
  have hcn : c + (-a) ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm hn)
  have answer := h (-a) v
  simp [hbn, hdn, hcn] at answer

/-- For every odd p ≥ 3, a partial machine testing equality of two factors
of the p-periodic mark sequence needs at least p² live states. -/
theorem quadratic_lower {p n : Nat} (hp : 3 ≤ p) (odd : Odd p) (m : Machine n)
    (correct : ∀ w, accepts m w ↔ EqualFactors p w) : p^2 ≤ n := by
  classical
  let : NeZero p := ⟨by omega⟩
  have live (z : ZMod p × ZMod p) : ∃ q, run m (some m.start) (pairWord z.1 z.2) = some q := by
    have h := (correct _).2 (zero_length z.1 z.2)
    unfold accepts at h
    cases e : run m (some m.start) (pairWord z.1 z.2) with
    | none => simp [e] at h
    | some q => exact ⟨_, rfl⟩
  let f (z : ZMod p × ZMod p) := (live z).choose
  have reaches (z : ZMod p × ZMod p) : run m (some m.start) (pairWord z.1 z.2) = some (f z) := (live z).choose_spec
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have same (u v : ZMod p) : accepts m (pairWord a b ++ probe u v) ↔ accepts m (pairWord c d ++ probe u v) := by
      unfold accepts
      simp only [run_append, reaches (a,b), reaches (c,d), eq]
    have test (u v : ZMod p) := (probe_test hp a b u v).symm.trans
      ((correct _).symm.trans ((same u v).trans ((correct _).trans (probe_test hp c d u v))))
    have unit : IsUnit ((2 : ZMod p)^p) := ((ZMod.isUnit_iff_coprime 2 p).2 odd.coprime_two_left).pow p
    have hx := first_unique hp _ _ _ _ test
    have hy := first_unique hp _ _ _ _ (fun v u => Iff.trans Iff.comm ((test u v).trans Iff.comm))
    exact Prod.ext (unit.mul_left_inj.mp hx) (unit.mul_left_inj.mp hy)
  simpa [sq, ZMod.card] using Fintype.card_le_of_injective f inj

/-- A sequence presented with at most m states can require at least (m−1)²
live states for its factor-equality language, for every m ≥ 3. -/
theorem worst_case_lower (m : Nat) (hm : 3 ≤ m) :
    ∃ p, 3 ≤ p ∧ Odd p ∧ p ≤ m ∧ ∀ n (a : Machine n),
      (∀ w, accepts a w ↔ EqualFactors p w) → (m-1)^2 ≤ n := by
  let p := if m % 2 = 1 then m else m-1
  have hp : 3 ≤ p := by dsimp [p]; split <;> omega
  have ho : Odd p := by rw [Nat.odd_iff]; dsimp [p]; split <;> omega
  have hi : p ≤ m := by dsimp [p]; split <;> omega
  have hl : m-1 ≤ p := by dsimp [p]; split <;> omega
  exact ⟨p, hp, ho, hi, fun _ a correct =>
    (Nat.pow_le_pow_left hl 2).trans (quadratic_lower hp ho a correct)⟩

end FactorEquality
