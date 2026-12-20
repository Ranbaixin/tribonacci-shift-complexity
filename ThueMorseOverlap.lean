module

public import Mathlib.Data.Nat.BinaryRec

/-! Thue's classical overlap-free result, in the precise form of the Walnut
example: equality of two length-(p+1) factors at separation p, with p positive. -/

@[expose] public section
namespace ThueMorse

/-- Reading a binary digit 1 toggles the parity of the digit sum. -/
def letter : Nat → Bool := Nat.binaryRec (motive := fun _ => Bool) false
  (fun bit _ parity => if bit then !parity else parity)

private theorem digit (bit : Bool) (n : Nat) :
    letter (Nat.bit bit n) = if bit then !(letter n) else letter n := by
  unfold letter
  exact Nat.binaryRec_eq bit n (Or.inl rfl)

theorem even_letter (n : Nat) : letter (2*n) = letter n := digit false n
theorem odd_letter (n : Nat) : letter (2*n+1) = !(letter n) := digit true n

def Overlap (i p : Nat) : Prop := ∀ j, j ≤ p → letter (i+j) = letter (i+p+j)

private theorem no_equal_even (i : Nat) (h : letter i = letter (i+1)) : i % 2 = 1 := by
  by_cases hodd : i % 2 = 1
  · exact hodd
  let j := i / 2
  have he : i = 2*j := by dsimp [j]; omega
  rw [he, even_letter, odd_letter] at h
  cases hval : letter j <;> simp [hval] at h

private theorem no_odd_period {i p : Nat} (h : Overlap i p) (odd : p % 2 = 1) : False := by
  have alternate (j : Nat) (hj : j < p) : letter (i+(j+1)) = !(letter (i+j)) := by
    have different : letter (i+j) ≠ letter (i+(j+1)) := by
      intro eq
      have a := no_equal_even (i+j) (by simpa [Nat.add_assoc] using eq)
      have eq' : letter (i+p+j) = letter (i+p+(j+1)) :=
        (h j (by omega)).symm.trans (eq.trans (h (j+1) (by omega)))
      have b := no_equal_even (i+p+j) (by simpa [Nat.add_assoc] using eq')
      omega
    cases hv : letter (i+j) <;> cases hv' : letter (i+(j+1)) <;> simp_all
  have span (j : Nat) (hj : j ≤ p) :
      letter (i+j) = if j % 2 = 0 then letter i else !(letter i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [alternate j (by omega), ih (by omega)]
      by_cases even : j % 2 = 0
      · have v : (j+1) % 2 ≠ 0 := by omega
        simp [even, v]
      · have v : (j+1) % 2 = 0 := by omega
        simp [even, v]
  have same := h 0 (Nat.zero_le p)
  have opp := span p (Nat.le_refl _)
  simp [odd] at opp
  simp at same
  rw [← same] at opp
  cases hv : letter i <;> simp [hv] at opp

private theorem halve {i q : Nat} (h : Overlap i (2*q)) : Overlap (i/2) q := by
  intro j hj
  have eq := h (2*j) (by omega)
  by_cases even : i % 2 = 0
  · rw [show i+2*j = 2*(i/2+j) by omega, show i+2*q+2*j = 2*(i/2+q+j) by omega,
      even_letter, even_letter] at eq
    exact eq
  · rw [show i+2*j = 2*(i/2+j)+1 by omega, show i+2*q+2*j = 2*(i/2+q+j)+1 by omega,
      odd_letter, odd_letter] at eq
    simpa using eq

/-- The existential overlap formula from the Walnut tutorial is false. -/
theorem overlap_free : ¬ ∃ i p, 1 ≤ p ∧ Overlap i p := by
  have exclude (p : Nat) : ∀ i, 1 ≤ p → ¬ Overlap i p := by
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro i pos overlap
      by_cases even : p % 2 = 0
      · have hp : p = 2*(p/2) := by omega
        exact ih (p/2) (by omega) (i/2) (by omega) (halve (by rwa [← hp]))
      · exact no_odd_period overlap (by omega)
  rintro ⟨i, p, hp, h⟩
  exact exclude p i hp h

end ThueMorse
