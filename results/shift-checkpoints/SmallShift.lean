module
public import Coding

@[expose] public section
namespace Multinacci.Dyadic
open CanonicalPoint
variable {d : ℕ} (hd : 2 ≤ d) (two : Bool)

def machine (hd : 2 ≤ d) (two : Bool) : Machine (capacity d two) where
  start := encode hd two (first hd)
  step i bit :=
    let a := phase d two i.val
    if bit then
      if a+1 < d then some (index hd two (a+1) 0 (rotate d (next d i.val))) else none
    else some (index hd two 0 (rotate d a) 0)
  output i := if two then third d i.val else next d i.val

def trace (p : List Bool) := run (machine hd two) (some (machine hd two).start) p

lemma trace_spec (p : List Bool) :
    if legal d 0 p then ∃ v, Shows d p v ∧ trace hd two p = some (encode hd two v)
    else trace hd two p = none := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨_,root hd,rfl⟩
  | append_singleton p bit ih =>
    have tr : trace hd two (p ++ [bit]) =
        (trace hd two p).bind (fun i => (machine hd two).step i bit) := by
      unfold trace
      rw [run_join]
      rfl
    rw [tr,legal_append]
    split at ih
    next h =>
      obtain ⟨v,showing,eq⟩ := ih
      rw [eq,h,showing.1]
      cases bit with
      | false =>
        refine ⟨_,advanceL hd showing,?_⟩
        simp only [Option.bind_some, machine, phase_enc]
        rfl
      | true =>
        by_cases e : v.a+1 < d
        · simp only [legal, e, ↓reduceIte, Bool.and_true]
          refine ⟨_,advanceR hd showing e,?_⟩
          simp only [machine,Option.bind_some,phase_enc,next_enc,e,↓reduceIte]
          rfl
        · simp [legal,e,machine,phase_enc]
    next h => simp [ih,h]

theorem correct (w : List Bool) :
    observe (machine hd two) w = shiftedBy d (offset two) w := by
  change (trace hd two w).map (machine hd two).output = _
  have h := trace_spec hd two w
  unfold shiftedBy
  split at h
  next ok =>
    obtain ⟨v,h,r⟩ := h
    rw [r, ok, ite_eq_left rfl, h.2.get hd (offset two) (by cases two <;> simp [offset])]
    cases two <;> simp [machine, offset, next_enc, third_enc]
  next bad => simp [h,bad]

end Multinacci.Dyadic
