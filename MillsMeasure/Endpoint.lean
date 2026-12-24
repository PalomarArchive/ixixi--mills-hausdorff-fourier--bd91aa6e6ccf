module

public import MillsMeasure.PrimeEstimates
public import MillsSchoenfeld.Main

@[expose] public section


/-! The precise endpoint estimate, with the decimal threshold converted
to a rational number. RH is discharged in the module importing Main. -/
section
namespace MillsMeasure

theorem schoenfeld_of_RH (h : RiemannHypothesis) : SchoenfeldInput := by
  intro x hx
  exact SchoenfeldRH.schoenfeldBoundStrict_of_riemannHypothesis h x
    (by convert hx using 1; norm_num)

end MillsMeasure
