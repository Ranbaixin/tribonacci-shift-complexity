module
public import Triple

/-! Prefix classes for shifts one and two. The phase-zero fibre remembers
the next letter. For shift two the phase-one fibre remembers a further letter. -/
@[expose] public section
namespace Multinacci.Dyadic
variable {d : ℕ}

def capacity (d : ℕ) (two : Bool) := d + (d-1) * (if two then 2 else 1)
def offset (two : Bool) := if two then 2 else 1

def number (d : ℕ) (two : Bool) (a b c : ℕ) : ℕ :=
  if a = 0 then b else
    if two then if a = 1 then d+c else d+d+(a-2)
    else d+(a-1)

def index (hd : 2 ≤ d) (two : Bool) (a b c : ℕ) : Fin (capacity d two) :=
  ⟨number d two a b c % capacity d two, Nat.mod_lt _ (by unfold capacity; omega)⟩

def encode (hd : 2 ≤ d) (two : Bool) (v : View d) : Fin (capacity d two) :=
  index hd two v.a v.b v.c

variable (hd : 2 ≤ d) (two : Bool) (v : View d)

theorem enc_val : (encode hd two v).val = number d two v.a v.b v.c := by
  have := v.ltA
  have := v.ltB
  have := v.ltC
  apply Nat.mod_eq_of_lt
  cases two <;> simp [number,capacity] <;> split_ifs <;> omega

def phase (d : ℕ) (two : Bool) (i : ℕ) : ℕ :=
  if i < d then 0 else
    if two then if i < d+d then 1 else i+2-(d+d)
    else i+1-d

def next (d i : ℕ) : ℕ := if i < d then i else 0
def third (d i : ℕ) : ℕ :=
  if i < d then if i = 0 then 1 else 0 else if i < d+d then i-d else 1

theorem phase_enc : phase d two (encode hd two v).val = v.a := by
  have := v.ltB
  have := v.ltC
  rw [enc_val]
  cases two <;> simp [number,phase] <;> split_ifs <;> omega

theorem next_enc : next d (encode hd two v).val = v.b := by
  have := v.ltB
  have := v.adjacent
  rw [enc_val]
  cases two <;> simp [number,next] <;> split_ifs <;> omega

theorem third_enc : third d (encode hd true v).val = v.c := by
  have := v.ltB
  have := v.ltC
  have := v.base
  have hi := v.high
  rw [enc_val]
  simp [third,number]
  split_ifs <;> first | omega | (specialize ‹v.a = 0 → _› (by omega); split at * <;> omega)

end Multinacci.Dyadic
