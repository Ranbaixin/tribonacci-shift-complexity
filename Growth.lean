module
public import ResidualLayers
public import ShiftCut

/-! A pointwise lower bound for every positive shift in the partial MSD model. -/
@[expose] public section
namespace Tribonacci.Growth
open Letter Finset
open scoped Classical

variable {s n : ℕ} (m : Machine n)

def reach (p : List Bool) := run m (some m.start) p

theorem run_join (q : Option (Fin n)) (p u : List Bool) :
    run m q (p ++ u) = run m (run m q p) u := by
  induction p generalizing q with
  | nil => rfl
  | cons bit p ih => exact ih _

theorem residual (ok : ∀ w, observe m w = shiftedBy s w) (p u : List Bool) :
    response m (reach m p) u = shiftedBy s (p ++ u) := by
  rw [← ok,observe,run_join]
  rfl

theorem defined (i : ℕ) : letterAt i ≠ none := by
  have h : i < (block (i+1) a).length := by have := grow (i+1); omega
  simp [letterAt,List.getElem?_eq_getElem h]

theorem phases (ok : ∀ w, observe m w = shiftedBy s w) (k : ℕ) :
    3 < (layer m k).card := by
  have zeros (j : ℕ) : legal a (List.replicate j false) = true := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ]; exact ih
  let q := fun p => signatureAt m k (reach m p)
  have mem (p) : q p ∈ layer m k := at_layer m k _
  have apart (p r v : List Bool) (long : k ≤ v.length)
      (left : legal a (p++v) = true) (right : legal a (r++v) = false) :
      q p ≠ q r := by
    intro eq
    have h := congrFun eq v
    simp only [q,signatureAt,restrictTo,ite_eq_left long,residual m ok,shiftedBy,
      left,right,Bool.false_eq_true,↓reduceIte] at h
    exact defined _ h
  let z := List.replicate k false
  have hz : legal a z = true := zeros k
  refine Finset.three_lt_card.mpr
    ⟨_,mem [],_,mem [true],_,mem [true,true],_,mem [true,true,true],?_,?_,?_,?_,?_,?_⟩
  · exact apart _ _ (true::true::false::z) (by simp only [z,List.length_cons,List.length_replicate]; omega) hz rfl
  · exact apart _ _ (true::true::false::z) (by simp only [z,List.length_cons,List.length_replicate]; omega) hz rfl
  · exact apart _ _ (true::true::false::z) (by simp only [z,List.length_cons,List.length_replicate]; omega) hz rfl
  · exact apart _ _ (true::false::z) (by simp only [z,List.length_cons,List.length_replicate]; omega) hz rfl
  · exact apart _ _ (true::false::z) (by simp only [z,List.length_cons,List.length_replicate]; omega) hz rfl
  · exact apart _ _ (false::z) (by simp only [z,List.length_cons,List.length_replicate]; omega) hz rfl

theorem interval {k : ℕ} (lo : cut k < s) (hi : s ≤ cut (k+1))
    (ok : ∀ w, observe m w = shiftedBy s w) : 2*k+5 ≤ n := by
  obtain ⟨u,rfl,diff,same⟩ := last_split s k lo hi
  have h := triple m u (fun x => reach m (access x))
    (by simpa only [residual m ok] using diff)
    (by simpa only [residual m ok] using same)
  have := phases m ok (u.length+1)
  have := at_zero m
  omega

theorem bracket {s : ℕ} (h : 0 < s) :
    ∃ j, cut j < s ∧ s ≤ cut (j+1) := by
  have aux (k : ℕ) (hk : s ≤ cut k) : ∃ j, cut j < s ∧ s ≤ cut (j+1) := by
    induction k with
    | zero => simp [cut] at hk; omega
    | succ k ih =>
      by_cases lo : cut k < s
      · exact ⟨k,lo,hk⟩
      exact ih (by omega)
  exact aux s (cut_ge s)

theorem lower (s k : ℕ) (h : cut k < s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy s w) : 2*k+5 ≤ n := by
  obtain ⟨j,lo,hi⟩ := bracket (s := s) (by omega)
  have bound := interval m lo hi ok
  by_cases lt : j+1 ≤ k
  · have := cut_mono lt
    omega
  omega

theorem logarithmic (s k : ℕ) (h : 2^k ≤ s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy s w) : 2*k+5 ≤ n :=
  lower s k (Nat.lt_of_lt_of_le (cut_pow k) h) n m ok

end Tribonacci.Growth
