module

public import Instances.Shift44
public import Instances.Shift81
public import Instances.Shift149
public import Instances.Shift274
public import Instances.Shift504
public import Instances.Shift927

namespace Tribonacci

/-- Exact live-state counts at six successive Tribonacci numeral weights. -/
public theorem six_additional_shifts :
    Exact 44 44 ∧ Exact 81 65 ∧ Exact 149 90 ∧ Exact 274 106 ∧
    Exact 504 150 ∧ Exact 927 200 :=
  ⟨Shift44.exact_count, Shift81.exact_count, Shift149.exact_count, Shift274.exact_count,
    Shift504.exact_count, Shift927.exact_count⟩

end Tribonacci
