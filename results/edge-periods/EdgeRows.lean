module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Basic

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

def signal (pick : E → A) (next : E → E) : ℕ → E → List A
  | 0, _ => []
  | n+1, e => pick e :: signal pick next n (next e)

variable {step : Q → A → Q} {o : Q → Bool} {l r : E → Q} {pick : E → A} {next : E → E}

theorem span_transfer (sp : Spans l r) (f g : Q → Bool)
    (h : ∀ e, f (l e) = f (r e) ↔ g (l e) = g (r e)) (x y : Q) :
    f x = f y ↔ g x = g y := by
  have aux (a b c d : Bool) :
      (a = b ↔ c = d) ↔ (a ^^ c) = (b ^^ d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact (aux _ _ _ _).mpr
    (sp (fun z => f z ^^ g z) (fun e => (aux _ _ _ _).mp (h e)) x y)

theorem signal_len (pick : E → A) (next : E → E) (n : ℕ) (e : E) :
    (signal pick next n e).length = n := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp [signal, ih]

theorem signal_test (tr : Follows step l r pick next) (o : Q → Bool)
    (e : E) (w : List A) :
    eval step o (l e) w ≠ eval step o (r e) w ↔
      w = signal pick next w.length e ∧ ¬ Calm o l r (hop next w.length e) := by
  induction w generalizing e with
  | nil => simp [eval, signal, hop, Calm]
  | cons a w ih =>
    change eval step o (step (l e) a) w ≠ eval step o (step (r e) a) w ↔ _
    simp only [List.length_cons, signal, hop, List.cons.injEq]
    by_cases ha : a = pick e
    · subst a
      rw [and_iff_right rfl]
      rcases (tr e).2.1 with ⟨u,v⟩ | ⟨u,v⟩
      · rw [u,v,ih]
      · rw [u,v,ne_comm,ih]
    · simp [ha, (tr e).2.2 a ha]

theorem on_edge (tr : Follows step l r pick next) (o : Q → Bool)
    (e : E) (n : ℕ) : Same step o n (l e) (r e) ↔ Calm o l r (hop next n e) := by
  constructor
  · intro h
    by_contra hbad
    have t := signal_test tr o e (signal pick next n e)
    rw [signal_len] at t
    exact t.mpr ⟨rfl,hbad⟩ (h _ (signal_len ..))
  · intro h w hw
    by_contra hbad
    have t := (signal_test tr o e w).mp hbad
    rw [hw] at t
    exact t.2 h

theorem observed (tr : Follows step l r pick next) (sp : Spans l r)
    (o : Q → Bool) (n : ℕ) (x y : Q) :
    Same step o n x y ↔ ∀ e, eval step o x (signal pick next n e) =
        eval step o y (signal pick next n e) := by
  refine ⟨fun h e => h _ (signal_len ..), ?_⟩
  intro h w hw
  by_cases hit : ∃ e, w = signal pick next n e
  · obtain ⟨e, rfl⟩ := hit
    exact h e
  · apply sp (fun z => eval step o z w) _ x y
    intro e
    by_contra hd
    have t := (signal_test tr o e w).mp hd
    rw [hw] at t
    exact hit ⟨e,t.1⟩

end LengthRows
