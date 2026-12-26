module
public import ExplicitWidth
public import EndTests
@[expose] public section

/-! Public entry points. The original geometric construction implication is
available via linear_of_construction. The strengthened results below use the
proved deferred installation and have no construction premise. -/
namespace MISR.Integration

theorem strengthened_segment_dissection : EpsilonDissection :=
  epsilon_of_linear Global.linear_dissection

theorem strengthened_segment_dissection_real : RealEpsilonDissection :=
  Global.real_dissection

end MISR.Integration
