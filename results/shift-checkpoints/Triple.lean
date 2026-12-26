module
public import Frame

/-! Exact three-letter windows. Only the first new letter and its successor
are needed as input when computing the updated three-letter window. -/
@[expose] public section
namespace Multinacci.Dyadic
open CanonicalPoint

structure View (d : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  ltA : a < d
  ltB : b < d
  ltC : c < d
  adjacent : a = 0 ∨ b = 0
  base : a = 0 → c = if b = 0 then 1 else 0
  high : 2 ≤ a → c = 1

variable {d : ℕ}

def first (hd : 2 ≤ d) : View d where
  a := 0
  b := 1
  c := 0
  ltA := by omega
  ltB := hd
  ltC := by omega
  adjacent := .inl rfl
  base := fun _ => rfl
  high := by omega

def left (hd : 2 ≤ d) (v : View d) : View d where
  a := 0
  b := rotate d v.a
  c := if rotate d v.a = 0 then 1 else 0
  ltA := by omega
  ltB := rot_lt _ v.ltA
  ltC := by split <;> omega
  adjacent := .inl rfl
  base := fun _ => rfl
  high := by omega

def right (hd : 2 ≤ d) (v : View d) (e : v.a + 1 < d) : View d where
  a := v.a+1
  b := 0
  c := rotate d v.b
  ltA := e
  ltB := by omega
  ltC := rot_lt _ v.ltB
  adjacent := .inr rfl
  base := by omega
  high := by
    intro h
    have t : v.b = 0 := by have := v.adjacent; omega
    simp [rotate,t,show 1 < d from hd]

def Shows (d : ℕ) (p : List Bool) (v : View d) : Prop :=
  lastOnes 0 p = v.a ∧ Frame d p [v.a,v.b,v.c]

variable (hd : 2 ≤ d)

theorem root : Shows d [] (first hd) := by
  refine ⟨rfl, Frame.start (n:=2) ?_⟩
  change [0,1,0] <+: block d 2 0
  change [0,1,0] <+: block d (1+1) 0
  rw [block,subst,ite_eq_left (show 0+1 < d from hd)]
  rw [← lifted]
  by_cases u : 2 < d <;> simp [subst,show 1 < d from hd,u]

theorem advanceL {v : View d} {p : List Bool} (h : Shows d p v) :
    Shows d (p ++ [false]) (left hd v) := by
  refine ⟨by simp [last_append,lastOnes,left], h.2.step false ?_⟩
  have tail : 0 :: pair (rotate d v.a) <+: [v.a,v.b].flatMap (subst d) :=
    adjacent hd _ _ v.adjacent
  obtain ⟨t,e⟩ := tail
  refine ⟨t ++ subst d v.c, ?_⟩
  change ([] ++ 0 :: pair (rotate d v.a)) ++ _ = _
  rw [List.nil_append, ← List.append_assoc, e]
  simp

theorem advanceR {v : View d} {p : List Bool} (h : Shows d p v)
    (ok : v.a+1 < d) : Shows d (p ++ [true]) (right hd v ok) := by
  refine ⟨by simp [last_append,lastOnes,right,h.1], h.2.step true ?_⟩
  change [0,v.a+1,0,rotate d v.b] <+: [v.a,v.b,v.c].flatMap (subst d)
  by_cases h' : v.b+1 < d <;> simp [subst,ok,rotate,h',List.cons_append]
  all_goals split <;> simp

end Multinacci.Dyadic
