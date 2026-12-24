module
-- Adapted from SchoenfeldRH (Apache-2.0) for the Lean module system. See NOTICE.

public import MillsSchoenfeld.Defs
public import MillsSchoenfeld.LargeRH
public import MillsSchoenfeld.Small

@[expose] public section


namespace SchoenfeldRH

/-- RH implies Schoenfeld's strict bound for `ψ` (Schoenfeld 1976, Theorem 10, (6.2)). -/
theorem schoenfeldBoundStrict_of_riemannHypothesis (hRH : RiemannHypothesis) : SchoenfeldBoundStrict := by
  intro x hx
  rcases le_or_gt x 30000 with h | h
  · exact schoenfeld_small x hx h
  · exact schoenfeld_large_of_RH hRH x h.le

end SchoenfeldRH
