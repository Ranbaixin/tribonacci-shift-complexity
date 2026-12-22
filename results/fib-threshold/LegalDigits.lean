module
public import Solution

@[expose] public section
namespace FibShift.LegalSeries

def applyDigits {m : ℕ} (M : Bool → Fin m → Fin m → ℕ)
    (v : Fin m → ℕ) (w : Word) : Fin m → ℕ :=
  w.foldr (fun b u i => ∑ j, M b i j * u j) v

def score {m : ℕ} (M : Bool → Fin m → Fin m → ℕ)
    (v t : Fin m → ℕ) (w : Word) : ℕ :=
  ∑ i, t i * applyDigits M v w i

/-- The shift is read MSD-first. Only legal shift strings, including empty, are constrained. -/
def Represents {m : ℕ} (M : Bool → Fin m → Fin m → ℕ) (v t : Fin m → ℕ) : Prop :=
  ∀ w, OK w → IsLeast {n : ℕ | ∃ A : Machine n, Generates A (value w)} (score M v t w)

def Dimensions : Set ℕ :=
  {m | ∃ (M : Bool → Fin m → Fin m → ℕ) (v t : Fin m → ℕ), Represents M v t}

abbrev Six := Fin 6 → ℕ

def init : Six := ![1,0,0,0,0,0]
def oneV : Six := ![0,1,0,1,1,1]
def move (b : Bool) (a : Six) : Six :=
  if b then
    ![0,a 0+a 1+a 2,0,a 3+a 1+a 2+a 0,a 0+2*a 1+a 2+a 5,a 0]
  else
    ![a 0,a 2,a 1,a 3+a 1+a 2,2*a 2,a 4+a 1]

def collect (a : Six) := 2*a 0+a 3+a 4+a 5
def vector : Word → Six
  | [] => init
  | b::w => move b (vector w)
def answer (w : Word) := collect (vector w)

/-- The first two cases are zero and one. After those the trailing run of zeros
is positive even, odd, or empty. Entries are written with N = Q + y. -/
inductive Track : Bool → V → Six → Prop where
  | first : Track false startV init
  | second : Track true singleV oneV
  | even (q : ℕ) :
      Track false ![0,0,1,q,q,q+2,0,0,0,0] ![0,1,0,q,2,0]
  | odd (p q y : ℕ) :
      Track false ![0,0,0,0,0,0,1,p,q,q+y] ![0,0,1,q,0,y]
  | endOne (p q y : ℕ) :
      Track true ![0,0,1,p,q,q+y,0,0,0,0] ![0,1,0,q,y,0]

lemma next {b t : Bool} {a : V} {u : Six}
    (h : Track t a u) (ok : b = true → t = false) :
    Track b (advance b a) (move b u) := by
  cases h with
  | first => cases b; exact .first; exact .second
  | second =>
    cases b
    · exact .odd 3 2 2
    · contradiction
  | even q =>
    cases b
    · convert Track.odd (q+1) (q+1) 3 using 1 <;> simp [advance,move,Nat.add_assoc]
    · convert Track.endOne (q+1) (q+1) 2 using 1 <;> simp [advance,move,Nat.add_assoc]
  | odd p q y =>
    cases b
    · convert Track.even (q+1) using 1 <;> simp [advance,move,Nat.add_assoc]
    · convert Track.endOne (p+1) (q+1) (y+1) using 1 <;>
        simp [advance,move,add_assoc,add_left_comm,add_comm]
  | endOne p q y =>
    cases b
    · convert Track.odd (p+1) (q+1) (y+1) using 1 <;>
        simp [advance,move,add_assoc,add_left_comm,add_comm]
    · contradiction

lemma track (w : Word) (h : OK w) : Track (last w) (counters w) (vector w) := by
  induction w with
  | nil => exact .first
  | cons b w ih => exact next (ih h.1) h.2

lemma finish_eq {b : Bool} {a : V} {u : Six} (h : Track b a u) :
    collect u = finish a := by
  cases h <;> simp [collect,finish,init,oneV,startV,singleV,add_comm]

lemma correct (w : Word) (h : OK w) :
    IsLeast {n : ℕ | ∃ A : Machine n, Generates A (value w)} (answer w) := by
  have eq : answer w = finish (counters w) := by
    exact finish_eq (track w h)
  rw [eq]
  have aux {n : ℕ} (A : Machine n) : Computes A (value w) ↔ Generates A (value w) := by
    simp only [Computes, Generates, isWord]
  obtain ⟨⟨A,hA⟩,e⟩ := counters_exact w h
  refine ⟨⟨A,(aux A).mp hA⟩,?_⟩
  rintro n ⟨M,t⟩
  exact e M ((aux M).mpr t)

def basic (j : Fin 6) : Six := fun i => if i=j then 1 else 0
def change (b : Bool) (i j : Fin 6) := move b (basic j) i
def out (j : Fin 6) := collect (basic j)

theorem six_possible : (6 : ℕ) ∈ Dimensions := by
  refine ⟨change,init,out,?_⟩
  have row (b : Bool) (i : Fin 6) (v : Six) :
      ∑ j, change b i j * v j = move b v i := by
    cases b <;> fin_cases i <;>
      simp [change,move,basic,add_mul,Finset.sum_add_distrib]
  have rep (w : Word) : applyDigits change init w = vector w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [vector,← ih]
      exact funext (fun i => row b i _)
  intro w
  have r : score change init out w = answer w := by
    rw [score, rep]
    simp [answer,out,collect,basic,add_mul,Finset.sum_add_distrib]
  rw [r]
  exact correct w

end FibShift.LegalSeries
