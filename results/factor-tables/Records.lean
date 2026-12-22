module
public import Ends

/-! Records of row labels compared at a single table. -/
@[expose] public section
namespace DiscreteTheory.Rows
universe u v
variable {α : Type u} {M : Type v}

abbrev Record (M : Type v) := Nat × (Int → M) × (Int → M)

def word (W : M → Int → α) (Q : Int) (A : Int → M) (t : Int) :=
  W (A (t/Q)) (t%Q)

def answer (W : M → Int → α) (Q : Int) (r : Record M) (x y z : Int) : Prop :=
  ∀ t : Int, 0 ≤ t → t < start Q r.1 + z →
    word W Q r.2.1 (x+t) = word W Q r.2.2 (y+t)

def blockOf (A : Int → M) (b : Int) (i : Fin 7) := A (b+i.val)

def boundary (r : Record M) :=
  (blockOf r.2.1 0, blockOf r.2.2 0,
    blockOf r.2.1 ((r.1 : Int)-5), blockOf r.2.2 ((r.1 : Int)-5))

theorem block_move (W : M → Int → α) {Q : Int} (pos : 0 < Q)
    {A B : Int → M} {a b : Int} (same : blockOf A a = blockOf B b)
    (i : Int) (lo : 0 ≤ i) (hi : i < 7*Q) :
    word W Q A (i+a*Q) = word W Q B (i+b*Q) := by
  have below := (Int.ediv_lt_iff_lt_mul pos).mpr hi
  have above := Int.ediv_nonneg lo (Int.le_of_lt pos)
  let j : Fin 7 := ⟨(i/Q).toNat, by omega⟩
  have e := congrFun same j
  have ej : (j.val : Int) = i/Q := by simp [j,above]
  unfold blockOf at e
  rw [ej,Int.add_comm a,Int.add_comm b] at e
  have nz := Int.ne_of_gt pos
  unfold word
  rw [Int.add_mul_ediv_right _ _ nz, Int.add_mul_ediv_right _ _ nz,
      Int.add_mul_emod_self_right, Int.add_mul_emod_self_right, e]

theorem first_seven (W : M → Int → α) {Q : Int} (pos : 0 < Q)
    {A B : Int → M} (same : blockOf A 0 = blockOf B 0)
    (i : Int) (lo : 0 ≤ i) (hi : i < 7*Q) :
    word W Q A i = word W Q B i := by
  simpa only [Int.zero_mul,Int.add_zero] using block_move W pos same i lo hi

theorem window_rows (W : M → Int → α) {Q : Int} (pos : 0 < Q)
    (A : Int → M) (N : Nat) (b : Int) :
    usesRows W Q N (fun j => word W Q A (b*Q+j)) := by
  intro i _
  refine ⟨A (b+i),?_⟩
  intro j jl ju
  simp only [row,start,word]
  rw [show b*Q+((i : Int)*Q+j)=j+(b+i)*Q by rw [Int.add_mul];omega,
    Int.add_mul_ediv_right _ _ (Int.ne_of_gt pos),Int.ediv_eq_zero_of_lt jl ju,
    Int.zero_add,Int.add_mul_emod_self_right,Int.emod_eq_of_lt jl ju]

def X (W : M → Int → α) (Q : Int) (r : Record M) (t : Int) := word W Q r.2.1 (Q+t)
def Y (W : M → Int → α) (Q : Int) (r : Record M) := word W Q r.2.2

def middle (W : M → Int → α) (Q : Int) (r : Record M) :=
  aligned Q (r.1-1) (X W Q r) (Y W Q r)

theorem located {W : M → Int → α} {Q : Int} (pos : 0 < Q)
    {r : Record M} (big : 6 ≤ r.1) {d : Int}
    (solitary : ∀ j, middle W Q r j ↔ j=d) : isolated W Q d := by
  refine ⟨r.1-1,X W Q r,Y W Q r,by omega,?_,?_,solitary⟩
  · change usesRows W Q (r.1-1) (fun j => word W Q r.2.1 (Q+j))
    simpa only [Int.one_mul] using window_rows W pos r.2.1 (r.1-1) 1
  · simpa only [Y,Int.zero_mul,Int.zero_add] using window_rows W pos r.2.2 (r.1-1+2) 0

theorem size_rows {Q : Int} (pos : 0 < Q) {n : Nat} (big : 6 ≤ n) :
    4*Q ≤ start Q (n-1) ∧ start Q (n-1) + Q = start Q n ∧
    6*Q ≤ start Q n ∧ ((n : Int)-5)*Q = start Q n - 5*Q := by
  have hl : 6*Q ≤ start Q n :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have e := next_start Q (n-1)
  rw [show n-1+1=n by omega] at e
  exact ⟨by omega,e.symm,hl,Int.sub_mul _ _ _⟩

theorem middle_of {W : M → Int → α} {Q : Int} (pos : 0 < Q)
    {r : Record M} (big : 6 ≤ r.1) {x y z : Int} (xl : 0 ≤ x) (xu : x < Q)
    (yl : 0 ≤ y) (yu : y < Q) (zl : 0 ≤ z)
    (ok : answer W Q r x y z) : middle W Q r (y-x) := by
  have size := size_rows pos big
  refine ⟨by omega,by omega,?_⟩
  intro j l u
  have e := ok (Q+j-x) (by omega) (by omega)
  unfold X Y
  rwa [show x+(Q+j-x)=Q+j by omega,
       show y+(Q+j-x)=Q+(y-x)+j by omega] at e

end DiscreteTheory.Rows
