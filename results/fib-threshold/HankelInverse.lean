module
public import Hankel
public import LegalRank

/-! Integral right inverses for the two blocks. Every entry is checked in Lean. -/
@[expose] public section

namespace FibShift.ZeroExtension

def recoveryInt : Fin 9 → Fin 9 → ℤ := ![
  ![0,1,0,0,-5,0,-4,0,8],
  ![-3,7,-10,2,-35,16,-30,-5,57],
  ![-2,3,-7,1,-18,12,-16,-4,30],
  ![5,-11,17,-3,59,-28,50,9,-96],
  ![-2,4,-6,2,-31,8,-22,-2,48],
  ![0,2,-8,1,-28,10,-18,-2,43],
  ![0,-1,9,-1,25,-10,15,1,-38],
  ![2,-4,6,-2,28,-8,21,2,-44],
  ![0,-1,0,0,5,-1,4,1,-8]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem right_inverse_int (i j : Fin 9) :
    ∑ k, (table i k : ℤ) * recoveryInt k j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end FibShift.ZeroExtension

namespace FibShift.LegalSeries

def recoveryInt : Fin 6 → Fin 6 → ℤ := ![
  ![0,1,0,-4,1,2],
  ![-2,0,1,0,3,-3],
  ![-2,2,0,-4,1,2],
  ![5,-4,-2,8,-8,3],
  ![2,-2,0,4,-2,-1],
  ![-3,3,1,-5,5,-2]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem right_inverse_int (i j : Fin 6) :
    ∑ k, (table i k : ℤ) * recoveryInt k j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end FibShift.LegalSeries
