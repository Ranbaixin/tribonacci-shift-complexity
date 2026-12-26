module
public import SafeLayers

/-! Pointwise bounds for positive canonical inputs, including the cut endpoints. -/
@[expose] public section
namespace Multinacci.CanonicalPoint

/-- The reset prefix turns all access words into positive legal inputs whenever
the suffix is legal. The same prefix works for every test in the refinement. -/
theorem zero_bound (d s : ℕ) (hd : 2 ≤ d) (u : List Bool)
    (leg : legal d 0 u = true) (hit : value d u + s = cut d (u.length+1))
    (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d s (true :: v)) :
    1+(d-1)*(u.count false + 1) ≤ n := by
  have pos : 0 < s := by
    have lt : value d u < weight d u.length := in_block u 0 leg
    rw [cut] at hit
    omega
  obtain ⟨_,⟨r,rfl⟩,reset_ok⟩ := reset hd pos
  let q := fun x : Fin d => reach m ((true::r) ++ access x.val)
  have resp (x : Fin d) (v : List Bool) (hv : legal d 0 v = true) :
      response m (q x) v = shiftedBy d s (access x.val ++ v) := by
    have valid : legal d 0 ((true::r) ++ (access x.val ++ v)) = true := by
      rw [(reset_ok _).2,access_legal _ x.isLt,hv]
    have e := ok (r ++ (access x.val ++ v)) valid
    have z : observe m ((true::r) ++ (access x.val ++ v)) = shiftedBy d s (access x.val ++ v) :=
      e.trans (reset_ok _).1
    rw [← List.append_assoc,observe,run_join] at z
    exact z
  have out (x : Fin d) : response m (q x) u = some (turn d (u.length+1) x.val) := by
    rw [resp x u leg,shiftedBy,access_legal _ x.isLt,ite_eq_left leg,access_value,
      Nat.add_assoc,hit,read_at hd _ _ _ x.isLt le_rfl,
      List.getElem?_append_right (by rw [stem_length]),stem_length,Nat.sub_self]
    rfl
  apply guarded_bound m hd u leg q
  · intro x
    rw [out]
    exact Option.some_ne_none _
  · intro x y e
    simp only [out,Option.some.injEq] at e
    exact Fin.ext (turn_inj _ _ _ x.isLt y.isLt e)
  · intro v longer valid x y
    have dv : value d v < weight d v.length := in_block v 0 valid
    have slack : cut d (u.length+1) ≤ cut d v.length := cut_mono longer
    have bound : value d v + s < cut d (v.length+1) := by rw [cut]; omega
    rw [resp x v valid,resp y v valid]
    simp only [shiftedBy,access_legal _ x.isLt,access_legal _ y.isLt,ite_eq_left valid]
    rw [access_value,access_value,Nat.add_assoc,Nat.add_assoc,
      read_at hd _ _ _ x.isLt bound.le,read_at hd _ _ _ y.isLt bound.le,
      List.getElem?_append_left (by rw [stem_length]; exact bound),
      List.getElem?_append_left (by rw [stem_length]; exact bound)]

/-- Every positive shift admits a distinguishing word whose zeros give
a lower bound for any machine correct on positive canonical numerals. -/
theorem zero_positions (d s j : ℕ) (hd : 2 ≤ d) (lo : cut d j < s) (hi : s ≤ cut d (j+1))
    (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d s (true :: v)) :
    ∃ u : List Bool, u.length = j ∧ legal d 0 u = true ∧
      value d u + s = cut d (j+1) ∧ 1+(d-1)*(u.count false + 1) ≤ n := by
  obtain ⟨u,rfl,leg,value_eq⟩ := spell j (cut d (j+1) - s) (d:=d) (by rw [cut] at hi ⊢; omega)
  have hit : value d u + s = cut d (u.length+1) := by omega
  exact ⟨u,rfl,leg,hit,zero_bound d s hd u leg hit n m ok⟩

/-- At a positive cut the distinguishing word may consist entirely of zeros. -/
theorem cut_bound (d k : ℕ) (hd : 2 ≤ d) (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d (cut d k) (true :: v)) :
    1+(d-1)*k ≤ n := by
  cases k with
  | zero =>
    have := m.start.isLt
    simp only [Nat.mul_zero,Nat.add_zero]
    omega
  | succ j =>
    have z : value d (List.replicate j false) = 0 := by
      clear ok
      induction j with
      | zero => rfl
      | succ i ih => simp [List.replicate_succ,value,ih]
    have h := zero_bound d (cut d (j+1)) hd (List.replicate j false) (zeros j)
      (by rw [z,Nat.zero_add,List.length_replicate]) n m ok
    simpa using h

/-- With no shift all d letters already occur on positive legal inputs.
Use 10 for letter zero and a run of i ones for the i-th positive letter. -/
theorem zero_shift (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d 0 (true :: v)) :
    d ≤ n := by
  have ones (i a : ℕ) (ha : a+i < d) : legal d a (List.replicate i true) = true := by
    induction i generalizing a with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ, legal, ite_eq_left (by omega)]
      exact ih _ (by omega)
  have plus (i : ℕ) :
      value d (List.replicate i true ++ [true]) = value d (access i) + 1 := by
    unfold access
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [List.replicate_succ,List.cons_append,value,List.length_append,
        List.length_replicate,List.length_singleton]
      rw [ih,Nat.add_assoc]
  have base (i : ℕ) :
      value d (access i) = ((before d i).flatMap (block d 0)).length := by
    simpa only [List.append_nil,List.length_nil,value,Nat.add_zero] using
      access_value (d:=d) i []
  have present (i : ℕ) (hi : i < d) : ∃ v, observe m (true::v) = some i := by
    cases i with
    | zero =>
      have a : 1 < d := hd
      have valid : legal d 0 [true,false] = true := by simp [legal,a]
      refine ⟨[false],?_⟩
      rw [ok [false] valid,shiftedBy,ite_eq_left valid,Nat.add_zero]
      change letterAt d (value d (access 1)) = some 0
      rw [base]
      exact read_at hd 0 0 1 a (Nat.zero_le _)
    | succ i =>
      have valid : legal d 0 (true::List.replicate i true) = true := by
        rw [← List.replicate_succ]
        exact ones _ _ (by omega)
      refine ⟨List.replicate i true,?_⟩
      rw [ok _ valid,shiftedBy,ite_eq_left valid,Nat.add_zero,
        ← List.replicate_succ,List.replicate_succ',plus,base,
        read_at hd 0 1 i (by omega) (by exact Nat.le_refl 1)]
      change some (rotate d i) = some (i+1)
      rw [rotate,ite_eq_left hi]
  have state (x : Fin d) : ∃ q : Fin n, m.output q = x.val := by
    obtain ⟨v,h⟩ := present x.val x.isLt
    unfold observe at h
    cases e : run m (some m.start) (true :: v) with
    | none => simp [e] at h
    | some q => exact ⟨q, by simpa [e] using h⟩
  let f := fun x => (state x).choose
  have out (x) : m.output (f x) = x.val := (state x).choose_spec
  have inj : Function.Injective f := by
    intro x y e
    apply Fin.ext
    rw [← out x,← out y,e]
  simpa using Fintype.card_le_of_injective f inj

/-- The pointwise positive-input bound includes equality at every cut,
including the empty cut with zero shift. -/
theorem positive_endpoint (d s k : ℕ) (hd : 2 ≤ d) (hs : cut d k ≤ s) (n : ℕ) (m : Machine n)
    (ok : ∀ v, legal d 0 (true :: v) = true →
      observe m (true :: v) = shiftedBy d s (true :: v)) :
    d + (d-1)*(k+1) ≤ d*n := by
  rcases lt_or_eq_of_le hs with lt|eq
  · exact positive d s k hd lt n m ok
  subst s
  by_cases hz : k = 0
  · subst k
    have h := zero_shift d hd n m ok
    have g := Nat.mul_le_mul_left d (le_trans hd h)
    simp only [Nat.zero_add,Nat.mul_one]
    omega
  have h := cut_bound d k hd n m ok
  have step : k+1 ≤ d*k := by
    have := Nat.mul_le_mul_right k hd
    omega
  calc
    _ ≤ d + (d-1)*(d*k) := Nat.add_le_add_left (Nat.mul_le_mul_left _ step) _
    _ = d*(1+(d-1)*k) := by rw [Nat.mul_left_comm (d-1) d k,Nat.mul_add d 1,Nat.mul_one]
    _ ≤ d*n := Nat.mul_le_mul_left d h

end Multinacci.CanonicalPoint
