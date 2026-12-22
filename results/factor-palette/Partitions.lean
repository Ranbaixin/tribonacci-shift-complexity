module
public import MarkClass

@[expose] public section
namespace FactorBound.Many
open scoped Classical
noncomputable section

variable {k : ℕ}

lemma accept_imp_live {n : ℕ} (s : Fin n) (f : Fin n → Col k → Option (Fin n))
    (out : Fin n → Bool) (d : Col k) (w : List (Col k)) (hit : accepts s f out (d::w)) :
    ∃ q, f s d = some q := by
  have dead (v : List (Col k)) :
      v.foldl (fun u c => u.bind (fun a => f a c)) (none : Option (Fin n)) = none := by
    induction v with
    | nil => rfl
    | cons x v ih => exact ih
  cases hd : f s d with
  | none =>
    unfold accepts at hit
    rw [List.foldl_cons, Option.bind_some, hd, dead] at hit
    contradiction
  | some q => exact ⟨q, rfl⟩

lemma accepts_congr {n : ℕ} (s : Fin n) (f : Fin n → Col k → Option (Fin n))
    (out : Fin n → Bool) {d e : Col k} (he : f s d = f s e) (w : List (Col k)) :
    accepts s f out (d::w) ↔ accepts s f out (e::w) := by
  simp only [accepts, List.foldl_cons, Option.bind_some, he]


variable {n c : ℕ} {I A : Type} [Fintype I] [DecidableEq I]

/-- Colour each row injectively. Distinct partitions, even after
renaming colours independently in each partition, need distinct live states. -/
theorem partitions (hn : 0 < n) (p : I → ℕ)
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
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → c ≤ m := by
  let _ : ∀ i, NeZero (p i) := fun i => ⟨(pos i).ne'⟩
  let L := phase p row j
  let R (d : Fin c) (x : Fin n) := L (reprOf (paint d) x)
  obtain ⟨q,δ,τ,gen⟩ := generated hn L R
  refine ⟨seq hn L R,q,δ,τ,gen,?_⟩
  intro m s f out correct
  have test (d : Fin c) (a : A) :
      ∃ r, accepts s f out (headCol hn d :: zeros hn c r) ∧
        ∀ x, red (L x) r = true ↔ paint d x = a := by
    obtain ⟨r,hr⟩ := mark_class p cop row j room inj (paint d) (distinct d) a
    refine ⟨r,(correct _).mpr ((compare hn L R d r).mpr ?_),hr⟩
    intro x
    apply Bool.eq_iff_iff.mpr
    change (red (phase p row j x) r = true ↔
      red (phase p row j (reprOf (paint d) x)) r = true)
    rw [hr,hr,repr_label (paint d) x]
  have live (d : Fin c) : ∃ z, f s (headCol hn d) = some z := by
    obtain ⟨r,h,_⟩ := test d (paint d ⟨0,hn⟩)
    exact accept_imp_live s f out _ (zeros hn c r) h
  let st (d : Fin c) := (live d).choose
  have hd (d : Fin c) : f s (headCol hn d) = some (st d) := (live d).choose_spec
  have refinePart (d e : Fin c) (he : st d = st e) (x y : Fin n)
      (same : paint e x = paint e y) : paint d x = paint d y := by
    have eq : f s (headCol hn d) = f s (headCol hn e) := by rw [hd,hd,he]
    obtain ⟨r,h,hr⟩ := test d (paint d y)
    have yes := (accepts_congr s f out eq _).mp h
    have col := (compare hn L R e r).mp ((correct _).mp yes)
    have agree : R e x = R e y := congrArg L (repr_eq _ x y same)
    apply (hr x).mp
    rw [col, agree, ← col]
    exact (hr y).mpr rfl
  have si : Function.Injective st := by
    intro d e h
    exact apart d e fun x y => ⟨refinePart e d h.symm x y, refinePart d e h x y⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective st si

end
end FactorBound.Many
