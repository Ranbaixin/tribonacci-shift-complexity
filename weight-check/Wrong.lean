import AdditionalShifts

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

example : Tribonacci.Exact 44 45 := by
  with_reducible exact Tribonacci.Shift44.exact_count
example : Tribonacci.Exact 45 44 := by
  with_reducible exact Tribonacci.Shift44.exact_count
example : Tribonacci.Exact 81 66 := by
  with_reducible exact Tribonacci.Shift81.exact_count
example : Tribonacci.Exact 82 65 := by
  with_reducible exact Tribonacci.Shift81.exact_count
example : Tribonacci.Exact 149 91 := by
  with_reducible exact Tribonacci.Shift149.exact_count
example : Tribonacci.Exact 150 90 := by
  with_reducible exact Tribonacci.Shift149.exact_count
example : Tribonacci.Exact 274 107 := by
  with_reducible exact Tribonacci.Shift274.exact_count
example : Tribonacci.Exact 275 106 := by
  with_reducible exact Tribonacci.Shift274.exact_count
example : Tribonacci.Exact 504 151 := by
  with_reducible exact Tribonacci.Shift504.exact_count
example : Tribonacci.Exact 505 150 := by
  with_reducible exact Tribonacci.Shift504.exact_count
example : Tribonacci.Exact 927 201 := by
  with_reducible exact Tribonacci.Shift927.exact_count
example : Tribonacci.Exact 928 200 := by
  with_reducible exact Tribonacci.Shift927.exact_count
