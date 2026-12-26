module
public import IterateDone
public import FuseUpdate
@[expose] public section

/-! The strengthened segment dissection. This file instantiates the original
DeferredInstallation statement with no new hypotheses. -/

namespace MISR.Integration.Global

theorem deferred : DeferredInstallation :=
  Iteration.deferred_of_update fun k _ => Iteration.update k

theorem linear_dissection : LinearSegmentDissection := linear_of_deferred deferred

theorem real_dissection : RealEpsilonDissection := real_of_deferred deferred

end MISR.Integration.Global

namespace MISR.Statement

theorem segment_dissection : Target := of_deferred MISR.Integration.Global.deferred

end MISR.Statement
