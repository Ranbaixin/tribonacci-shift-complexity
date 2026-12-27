import AdditionalShifts

example : Tribonacci.Exact 44 44 := Tribonacci.Shift44.exact_count
example : Tribonacci.Exact 81 65 := Tribonacci.Shift81.exact_count
example : Tribonacci.Exact 149 90 := Tribonacci.Shift149.exact_count
example : Tribonacci.Exact 274 106 := Tribonacci.Shift274.exact_count
example : Tribonacci.Exact 504 150 := Tribonacci.Shift504.exact_count
example : Tribonacci.Exact 927 200 := Tribonacci.Shift927.exact_count
example : Tribonacci.Exact 44 44 ∧ Tribonacci.Exact 81 65 ∧ Tribonacci.Exact 149 90 ∧ Tribonacci.Exact 274 106 ∧ Tribonacci.Exact 504 150 ∧ Tribonacci.Exact 927 200 := Tribonacci.six_additional_shifts
#print axioms Tribonacci.six_additional_shifts
#print axioms Tribonacci.Shift44.exact_count
#print axioms Tribonacci.Shift81.exact_count
#print axioms Tribonacci.Shift149.exact_count
#print axioms Tribonacci.Shift274.exact_count
#print axioms Tribonacci.Shift504.exact_count
#print axioms Tribonacci.Shift927.exact_count
#print axioms Tribonacci.Windows.correct
#print axioms Tribonacci.optimal
#print axioms Tribonacci.intervalJoin
#print axioms Tribonacci.intervalAll
#print axioms Tribonacci.consistentOfRows
