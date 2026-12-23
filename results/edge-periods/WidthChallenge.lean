module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace LengthRows

variable {Q A E : Type}

/-- Read a word from an arbitrary state of a deterministic binary-output machine. -/
def eval (step : Q → A → Q) (o : Q → Bool) (x : Q) (w : List A) : Bool :=
  o (w.foldl step x)

/-- Equality for every suffix of length exactly n. -/
def Same (step : Q → A → Q) (o : Q → Bool) (n : ℕ) (x y : Q) : Prop :=
  ∀ w : List A, w.length = n → eval step o x w = eval step o y w

def Period (step : Q → A → Q) (o : Q → Bool) (d : ℕ) : Prop :=
  ∃ s : ℕ, ∀ n : ℕ, s ≤ n → ∀ x y, Same step o n x y ↔ Same step o (n + d) x y

/-- An undirected graph, expressed through the two ends of each edge. -/
def Spans (l r : E → Q) : Prop :=
  ∀ c : Q → Bool, (∀ e, c (l e) = c (r e)) → ∀ x y, c x = c y

/-- The selected letter preserves the next edge, possibly reversing its ends.
    Every other letter merges the current pair. -/
def Follows (step : Q → A → Q) (l r : E → Q) (pick : E → A) (next : E → E) : Prop :=
  ∀ e, l e ≠ r e ∧
    ((step (l e) (pick e) = l (next e) ∧ step (r e) (pick e) = r (next e)) ∨
     (step (l e) (pick e) = r (next e) ∧ step (r e) (pick e) = l (next e))) ∧
    ∀ a, a ≠ pick e → step (l e) a = step (r e) a

def hop (next : E → E) : ℕ → E → E
  | 0, e => e
  | n+1, e => hop next n (next e)

def Calm (o : Q → Bool) (l r : E → Q) (e : E) : Prop := o (l e) = o (r e)

variable {C : Type}

/-- Exact-length row equality for outputs in an arbitrary type. -/
def MatchRows (step : Q → A → Q) (f : Q → C) (n : ℕ) (x y : Q) : Prop :=
  ∀ w : List A, w.length = n → f (w.foldl step x) = f (w.foldl step y)

end LengthRows

namespace ExactWidth
open LengthRows
variable {Q A E C : Type}
variable {step : Q → A → Q} {l r : E → Q} {pick : E → A} {next : E → E}

/-- A common shift for all output assignments. -/
theorem uniform_shift [Fintype E] [Nonempty E] [Fintype Q]
    (tr : Follows step l r pick next) (sp : Spans l r) (s : ℕ) :
    ∃ p : ℕ, s < p ∧ ∀ (f : Q → C) n, Fintype.card Q - 2 ≤ n →
      ∀ x y, MatchRows step f n x y ↔ MatchRows step f (n+p) x y := by sorry

/-- Any eventual period works from |Q|-2, for arbitrary output sets. -/
theorem onset_bound [Fintype E] [Nonempty E] [Fintype Q]
    (tr : Follows step l r pick next) (sp : Spans l r) (f : Q → C) (s d : ℕ)
    (per : ∀ j, s ≤ j → ∀ x y, MatchRows step f j x y ↔ MatchRows step f (j+d) x y)
    (n : ℕ) (hn : Fintype.card Q - 2 ≤ n) (x y : Q) :
    MatchRows step f n x y ↔ MatchRows step f (n+d) x y := by sorry

/-- Every size at least three admits a minimal accessible binary example
    with the largest possible transient, even with a zero loop at the start. -/
theorem tight (k : ℕ) :
    ∃ (t : Fin (k+3) → Bool → Fin (k+3)) (b : Fin (k+3) → Bool)
      (u v : Fin (k+2) → Fin (k+3)) (a : Fin (k+2) → Bool)
      (g : Fin (k+2) → Fin (k+2)),
      Spans u v ∧ Follows t u v a g ∧ t 0 false = 0 ∧
      (∀ x, ∃ w : List Bool, w.foldl t 0 = x) ∧
      (∀ x y, x ≠ y → ∃ w, eval t b x w ≠ eval t b y w) ∧
      ∀ n d : ℕ, 0 < d →
        ((∀ x y, MatchRows t b n x y ↔ MatchRows t b (n+d) x y) ↔ k+1 ≤ n) := by sorry

/-- For binary outputs and recurrent edges the periods are exactly the
    shifts preserving output agreement on each edge. -/
theorem cyclic_test (tr : Follows step l r pick next) (sp : Spans l r)
    {N : ℕ} (pos : 0 < N) (cycle : ∀ e, hop next N e = e) (o : Q → Bool) (d : ℕ) :
    Period step o d ↔ ∀ e, Calm o l r e ↔ Calm o l r (hop next d e) := by sorry

/-- A minimal accessible binary example with least positive eventual period 120. -/
theorem period_120 :
    ∃ (t : Fin 14 → Bool → Fin 14) (b : Fin 14 → Bool) (q : Fin 14),
      t q false = q ∧ (∀ x, ∃ w : List Bool, w.foldl t q = x) ∧
      (∀ x y, x ≠ y → ∃ w, eval t b x w ≠ eval t b y w) ∧
      ∀ d : ℕ, Period t b d ↔ 120 ∣ d := by sorry

end ExactWidth
