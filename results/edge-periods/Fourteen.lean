module
public import Onset

@[expose] public section
namespace LengthRows.Fourteen

abbrev V := Fin 14
abbrev I := Fin 16
def step (i : V) (a : Bool) : V :=
  if a then ([1,2,0,2,2,2,1,3,4,5,3,12,13,6] : List V).get ⟨i.val,i.isLt⟩
  else ([7,7,7,8,9,6,10,10,10,10,11,11,8,7] : List V).get ⟨i.val,i.isLt⟩
def bit (i : V) := decide (i.val = 0 ∨ i.val = 4)

def left (i : I) := ([0,1,2,6,10,11,12,13,1,7,3,8,4,9,5,6] : List V).get ⟨i.val,i.isLt⟩
def right (i : I) := ([1,2,0,0,7,10,3,2,3,8,4,9,5,6,1,7] : List V).get ⟨i.val,i.isLt⟩
def sel (i : I) := ([true,true,true,false,false,true,true,true,false,true,false,true,false,true,false,true] : List Bool).get ⟨i.val,i.isLt⟩
def move (i : I) := ([1,2,0,4,5,6,7,3,9,10,11,12,13,14,15,8] : List I).get ⟨i.val,i.isLt⟩

theorem act : Follows step left right sel move := by
  unfold Follows
  decide +kernel

theorem spans : Spans left right := by
  intro c h
  have h0 : c (0 : V) = c 0 := rfl
  have h1 : c (1 : V) = c 0 := Eq.trans (h 0).symm h0
  have h2 : c (2 : V) = c 0 := Eq.trans (h 1).symm h1
  have h6 : c (6 : V) = c 0 := Eq.trans (h 3) h0
  have h13 : c (13 : V) = c 0 := Eq.trans (h 7) h2
  have h3 : c (3 : V) = c 0 := Eq.trans (h 8).symm h1
  have h4 : c (4 : V) = c 0 := Eq.trans (h 10).symm h3
  have h5 : c (5 : V) = c 0 := Eq.trans (h 12).symm h4
  have h9 : c (9 : V) = c 0 := Eq.trans (h 13) h6
  have h7 : c (7 : V) = c 0 := Eq.trans (h 15).symm h6
  have h10 : c (10 : V) = c 0 := Eq.trans (h 4) h7
  have h11 : c (11 : V) = c 0 := Eq.trans (h 5) h10
  have h12 : c (12 : V) = c 0 := Eq.trans (h 6) h3
  have h8 : c (8 : V) = c 0 := Eq.trans (h 9).symm h7
  have all : ∀ x : V, c x = c 0 := by
    simp only [V, Fin.forall_fin_succ]
    exact ⟨trivial,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,fun i => Fin.elim0 i⟩
  exact fun x y => (all x).trans (all y).symm

set_option maxRecDepth 4000 in
theorem returns : ∀ e, hop move 120 e = e := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem short : ∀ d : Fin 120,
    (∀ e, Calm bit left right e ↔ Calm bit left right (hop move d.val e)) → d.val = 0 := by
  unfold Calm
  decide +kernel

theorem exact_period (d : ℕ) : Period step bit d ↔ 120 ∣ d := by
  rw [period_iff act spans (by decide : 0 < 120) returns]
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    apply short ⟨d % 120, by omega⟩
    intro e
    have red : hop move d e = hop move (d % 120) e := by
      have u := Nat.mod_add_div d 120
      rw [Nat.mul_comm] at u
      conv => lhs; rw [← u,hop_add,hop_mul returns]
    exact red ▸ h e
  · rintro ⟨m,rfl⟩ e
    rw [Nat.mul_comm, hop_mul returns]

def access (i : V) : List Bool :=
  ([[true,false,true,true,true],
    [true,true,true,true],
    [true,false,true,true],
    [true,false,false,true],
    [true,false,true],
    [true,false,true,false,true],
    [true,true,true],
    [true,true,false],
    [true,false],
    [true,false,true,false],
    [true,false,false],
    [true,true,true,false,false],
    [true],
    [true,true]] : List (List Bool)).get ⟨i.val,i.isLt⟩

theorem reached : ∀ i, (access i).foldl step 11 = i := by
  decide +kernel

def columns : List (List Bool) :=
  [[],
    [true],
    [false,true],
    [true,true],
    [true,false,true],
    [true,true,true],
    [false,true,false,true],
    [false,true,true,true],
    [true,false,true,false,true]]

set_option maxHeartbeats 1200000 in
theorem separated : ∀ x y, columns.map (eval step bit x) =
    columns.map (eval step bit y) → x = y := by
  decide +kernel

theorem minimal (x y : V) (ne : x ≠ y) : ∃ w, eval step bit x w ≠ eval step bit y w := by
  by_contra h
  apply ne
  apply separated
  have eq : eval step bit x = eval step bit y :=
    funext fun w => by_contradiction fun no => h ⟨w,no⟩
  rw [eq]

end LengthRows.Fourteen
