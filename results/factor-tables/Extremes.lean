module
public import WordRows

/-! A row overlap detects every extremal occurrence in a one-row window. -/
@[expose] public section
namespace DiscreteTheory.Rows
universe u
variable {α : Type u}

/-- Without any maximal overlap the occurrence has neighbours on both sides. -/
theorem neighbours {Q t : Int} {N : Nat} {X Y : Int → α}
    (pos : 0 < Q) (many : 0 < N)
    (matchXY : occurs Q N X Y t) (no : ¬witness Q N X Y t) :
    (∃ v, occurs Q N X Y v ∧ v < t) ∧ (∃ w, occurs Q N X Y w ∧ t < w) := by
  obtain ⟨p,q,hp,pl,hq,ql,g,gp,gq,e⟩ :=
    concatenate pos many (one pos matchXY no)
  obtain ⟨tl,tu,ok⟩ := matchXY
  constructor
  · refine ⟨t-p,⟨by omega,by omega,?_⟩,by omega⟩
    intro j l r
    rw [ok j l r,←e (t+j) (by omega) (by omega),←e (t-p+j) (by omega) (by omega)]
    exact (congrArg g (show t+j=t-p+j+p by omega)).trans (gp (t-p+j))
  · refine ⟨t+q,⟨by omega,by omega,?_⟩,by omega⟩
    intro j l r
    rw [ok j l r,←e (t+j) (by omega) (by omega),←e (t+q+j) (by omega) (by omega)]
    exact (gq (t+j)).symm.trans (congrArg g (by omega))

theorem extremal_overlap (Q : Int) (N : Nat) (X Y : Int → α) (t : Int)
    (pos : 0 < Q) (many : 0 < N) (ok : occurs Q N X Y t)
    (extreme : (∀ v, occurs Q N X Y v → t ≤ v) ∨ (∀ v, occurs Q N X Y v → v ≤ t)) :
    witness Q N X Y t := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨⟨v,hv,lt⟩,w,hw,gt⟩ := neighbours pos many ok bad
  rcases extreme with h|h
  · exact Int.not_le.mpr lt (h v hv)
  · exact Int.not_le.mpr gt (h w hw)

end DiscreteTheory.Rows
