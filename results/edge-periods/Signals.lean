module
public import Counting

@[expose] public section
namespace LengthRows

variable {Q A E : Type}
variable {step : Q → A → Q} {o : Q → Bool} {l r : E → Q} {pick : E → A} {next : E → E}
variable [Fintype E] [Nonempty E] [Fintype Q]

/-- The number of different length-n edge words does not exceed the
    number of states minus one, even for a redundant graph. -/
theorem count_signal (tr : Follows step l r pick next) (n : ℕ) :
    count (signal pick next n) < Fintype.card Q := by
  classical
  let S := Finset.univ.image (signal pick next n)
  have : Nonempty Q := Nonempty.map l ‹Nonempty E›
  let mark (e : E) : Q → Bool := fun x => decide (x = l (hop next n e))
  let choose (w : List A) := if h : w ∈ S then
      (Finset.mem_image.mp h).choose else Classical.arbitrary E
  let c (w : List A) (x : Q) := eval step (mark (choose w)) x w
  have sc : count (signal pick next n) = S.card := by
    unfold count S
    congr 2
    all_goals exact Subsingleton.elim _ _
  rw [sc]
  apply private_pairs S c
  intro w hw
  let e := choose w
  have sig : signal pick next n e = w := by
    simp only [e, choose, dite_eq_left hw]
    exact (Finset.mem_image.mp hw).choose_spec.2
  have len : w.length = n := by rw [← sig, signal_len]
  refine ⟨l e,r e,?_,?_⟩
  · apply (signal_test tr (mark e) e w).mpr
    rw [len]
    refine ⟨sig.symm, ?_⟩
    simp [Calm,mark,(tr (hop next n e)).1.symm]
  · intro v hv diff
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hv
    by_contra hn
    have eq := ((signal_test tr (mark (choose _)) e _).mp hn).1
    rw [signal_len,sig] at eq
    exact diff eq

theorem signal_stable (tr : Follows step l r pick next) :
    Stable pick next (Fintype.card Q - 2) := by
  apply stationary _ (fun n => count (signal pick next n)) (count_pos _)
    (count_signal tr) _ (fun _ _ a => stable_later a)
  intro n bad
  apply count_split
  · intro x y eq
    rw [sig_last, sig_last] at eq
    exact (List.append_inj' eq rfl).1
  · unfold Stable at bad
    simp only [not_forall] at bad
    obtain ⟨x,y,eq,ne⟩ := bad
    refine ⟨x,y,eq,fun h => ne ?_⟩
    rw [sig_last, sig_last, eq] at h
    exact List.singleton_inj.mp (List.append_cancel_left h)

end LengthRows
