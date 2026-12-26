module
import WeightedComplete
import WeightedRational
-- BEGIN deferred proof imports
import EndOpenReserve
import FusePrimitive
import IterateArith
import IterateNorm
import IterateState
import IterateNext
import SewArrival
import EndOpenCost
import EndOpen
import Fuse
import FuseAll
import FuseFresh
import FuseNorm
import FusePack
import IterateStep
import FuseUpdate
import IterateInitial
import IterateTrace
import IterateElect
import SewCharts
import SewLayer
import SewCost
import SewRows
import SewStage
import SewSharp
import SewPieces
import FuseFinish
import IterateDone
import SegmentComplete
import ExplicitWidth
-- END deferred proof imports
import FinalRendering
import ResResult
import PhaseResult
import BirthResult
import CutExact
import ClockChecks
import Root
open MISR.Integration
#print MISR.Integration.GeometricConstruction
#print MISR.Integration.EpsilonDissection
#print MISR.Integration.RealEpsilonDissection
#print MISR.Integration.strengthened_segment_dissection
#check MISR.Integration.Thin.isolate_all
#check MISR.Integration.Thin.isolate_linear
#print axioms MISR.Integration.binary_availability
#print axioms MISR.Integration.rebook
#print axioms MISR.Integration.fromChange
#print axioms MISR.Integration.transferred_binary
#print axioms MISR.Integration.transfer_record
#print axioms MISR.Integration.progress_carries
#print axioms MISR.Integration.install_ends
#print axioms MISR.Integration.completeReal
#print axioms MISR.Integration.install_real
#print axioms MISR.Integration.strip_cap
#print axioms MISR.Integration.rows_cap
#print axioms MISR.Integration.improved_fullFactor
#print axioms MISR.Integration.trail_cap_fails
#print axioms MISR.Integration.old_cap_superlinear
#print axioms MISR.Integration.contraction_scale
#print axioms MISR.Integration.Rebuild.growth
#print axioms MISR.Walk.Marked.Family.overlay_count
#print axioms MISR.Walk.Marked.Family.installed_counts
#print axioms MISR.Integration.retained_finite
#print axioms MISR.Integration.slots_exist
#print axioms MISR.Integration.Reads.raw_cap
#print axioms MISR.Integration.shadow
#print axioms MISR.Integration.idleTiling
#print axioms MISR.Integration.readyOfTiling
#print axioms MISR.Integration.Drawing.ready
#print axioms MISR.Integration.Drawing.presented
#print axioms MISR.Integration.Drawing.sweep_step
#print axioms MISR.Integration.Descent.scales
#print axioms MISR.Integration.Schedule.choose
#print axioms MISR.Integration.Schedule.scales
#print axioms MISR.Integration.glue_scales
#print axioms MISR.Integration.segment_bound_of_scales
#print axioms MISR.Integration.generic_segments
#print axioms MISR.Integration.linear_of_construction
#print axioms MISR.Integration.strengthened_segment_dissection
#print axioms MISR.Integration.Thin.isolate_all
#print axioms MISR.Integration.Thin.isolate_linear
#print axioms MISR.Integration.strengthened_segment_dissection_real

#print axioms MISR.Integration.Destination.movedShort
#print axioms MISR.Integration.Destination.pathBound
#print axioms MISR.Integration.Destination.pathCap
#print axioms MISR.Integration.Destination.pathBudget_le
#print axioms MISR.Integration.Destination.mixedPrice_le
#print axioms MISR.Integration.Destination.classifiedDivision
#print axioms MISR.Integration.Destination.projectAll
#print axioms MISR.Integration.Destination.transferCert
#print axioms MISR.Integration.Destination.transferReady
#print axioms MISR.Integration.Destination.transferredShort
#print axioms MISR.Integration.Destination.mixedBound
#print axioms MISR.Integration.Destination.protected_iff
#print axioms MISR.Integration.Destination.ringCap
#print axioms MISR.Integration.Destination.sBounds
#print axioms MISR.Integration.Destination.mixedOfReads
#print axioms MISR.Integration.Destination.strip_count
#print axioms MISR.Integration.Destination.pathLayer
#print axioms MISR.Integration.Destination.pathLift
#print axioms MISR.Integration.Destination.readsOffers
#print axioms MISR.Integration.Destination.PathRealization.target
#print axioms MISR.Integration.Destination.pathLifts
#print axioms MISR.Integration.Destination.pathLocalLift
#print axioms MISR.Integration.Destination.ringLayer
#print axioms MISR.Integration.Destination.uniqueRows
#print axioms MISR.Integration.Destination.splitExists
#print axioms MISR.Integration.Destination.merge_covered
#print axioms MISR.Integration.Destination.merge_offer
#print axioms MISR.Integration.Destination.merge_edge
#print axioms MISR.Integration.Destination.merge_size
#print axioms MISR.Integration.Destination.merge_rows
#print axioms MISR.Integration.Destination.assemble
#print axioms MISR.Integration.Destination.Complete.reads
#print axioms MISR.Integration.Destination.oneVersion
#print axioms MISR.Integration.Destination.allowance_sum
#print axioms MISR.Integration.Destination.simultaneous
#print axioms MISR.Integration.Destination.entryMem
#print axioms MISR.Integration.Destination.entryClock
#print axioms MISR.Integration.Destination.legConvex
#print axioms MISR.Integration.Destination.arcMap_full
#print axioms MISR.Integration.Destination.arcMap_unique
#print axioms MISR.Integration.Destination.freshPort
#print axioms MISR.Integration.Destination.pendingFamily
#print axioms MISR.Integration.Destination.transferAllowance
#print axioms MISR.Integration.Destination.destination
#print axioms MISR.Integration.Destination.exposedGap
#print axioms MISR.Integration.Destination.movedGap
#print axioms MISR.Integration.Destination.joinedTogether
#print axioms MISR.Integration.Destination.RowChart.broken
#print axioms MISR.Integration.Destination.RowChart.forward
#print axioms MISR.Integration.Destination.RowChart.arcOfEdge
#print axioms MISR.Integration.Destination.RowChart.walk
#print axioms MISR.Integration.Destination.RowChart.brokenLift
#print axioms MISR.Integration.Destination.exposedLift
#print axioms MISR.Integration.Destination.RowChart.residue_iff
#print axioms MISR.Integration.Destination.RowChart.permitted_one
#print axioms MISR.Integration.Destination.RowChart.permittedLift
#print axioms MISR.Integration.Destination.RowChart.permittedOfLegal
#print axioms MISR.Integration.Destination.RowChart.permitted_iff
#print axioms MISR.Integration.Destination.RowChart.Cursors.follow
#print axioms MISR.Integration.Destination.RowChart.Cursors.test
#print axioms MISR.Integration.Destination.RowChart.allPermitted
#print axioms MISR.Integration.Destination.oneOrigin
#print axioms MISR.Integration.Destination.Through.invert
#print axioms MISR.Integration.Destination.carriedEdges
#print axioms MISR.Integration.Destination.splitActive
#print axioms MISR.Integration.Destination.RowChart.atBoundary
#print axioms MISR.Integration.Destination.openedLocalLift
#print axioms MISR.Integration.Destination.openedHistory
#print axioms MISR.Integration.Destination.openedShared
#print axioms MISR.Integration.Destination.openedSingle
#print axioms MISR.Integration.Destination.exposedOffers
#print axioms MISR.Integration.Destination.rawOpened_iff
#print axioms MISR.Integration.Destination.passLift
#print axioms MISR.Integration.Destination.passPair
#print axioms MISR.Integration.Destination.checkedPair
#print axioms MISR.Integration.Destination.checkedLocalLift
#print axioms MISR.Integration.Destination.checkedInvariant
#print axioms MISR.Integration.Destination.concretePath
#print axioms MISR.Integration.Destination.destinationPathLift
#print axioms MISR.Integration.Destination.rephasePair
#print axioms MISR.Integration.Destination.destinationLocalLift
#print axioms MISR.Integration.Destination.rephasedDestination
#print axioms MISR.Integration.Destination.newlyExposedPath
#print axioms MISR.Integration.Destination.newEdgeLocalLift
#print axioms MISR.Integration.Destination.destinationWithLift
#print axioms MISR.Integration.Destination.noCursorAcrossCut
#print axioms MISR.Integration.Destination.Regression.endpointRegression
#check MISR.Integration.Destination.destinationWithLift
#check MISR.Integration.Destination.newEdgeLocalLift

#print axioms MISR.Integration.Destination.Native.Split.sub
#print axioms MISR.Walk.Opened.Run.offer_of_safe
#print axioms MISR.Integration.Destination.Native.Origin.zone_le
#print axioms MISR.Integration.Destination.Native.Origin.unique
#print axioms MISR.Integration.Destination.Native.Origin.convex
#print axioms MISR.Integration.Destination.Native.Origin.follow
#print axioms MISR.Integration.Destination.Native.Origin.step_iff
#print axioms MISR.Integration.Destination.Native.Origin.cut_swap
#print axioms MISR.Integration.Destination.Native.Origin.testArc
#print axioms MISR.Integration.Destination.Native.Origin.keep_iff
#print axioms MISR.Integration.Destination.Native.Origin.legal
#print axioms MISR.Integration.Destination.Native.elementary
#print axioms MISR.Integration.Destination.Native.chooseTiles
#print axioms MISR.Integration.Destination.Native.fittedSplit
#print axioms MISR.Integration.Destination.Native.splitPrice_le
#print axioms MISR.Integration.Destination.Native.splitCost
#print axioms MISR.Integration.Destination.Native.splitPair
#print axioms MISR.Integration.Destination.Native.splitReady
#print axioms MISR.Integration.Destination.Native.splitBound
#print axioms MISR.Integration.Destination.Native.localEdges
#print axioms MISR.Integration.Destination.Native.pathLift
#print axioms MISR.Integration.Destination.Native.screenLift
#print axioms MISR.Integration.Destination.Native.screenPair
#print axioms MISR.Integration.Destination.Native.pairs
#print axioms MISR.Integration.Destination.Native.sealedLift
#print axioms MISR.Integration.Destination.Native.CutLog.birth_charge
#print axioms MISR.Integration.Destination.Native.CutLog.unique_version
#print axioms MISR.Integration.Destination.Native.CutLog.valid_version
#print axioms MISR.Integration.Destination.Native.CutLog.mem_lost
#print axioms MISR.Integration.Destination.Native.CutLog.disjoint
#print axioms MISR.Integration.Destination.Native.CutLog.mem_seen
#print axioms MISR.Integration.Destination.Native.CutLog.seen_card
#print axioms MISR.Integration.Destination.Native.CutLog.distinct_total
#print axioms MISR.Integration.Destination.Native.CutLog.after_sub
#print axioms MISR.Integration.Destination.Native.CutLog.mem_after
#print axioms MISR.Integration.Destination.Native.CutLog.after_eq
#print axioms MISR.Integration.Destination.Native.CutLog.deficit
#print axioms MISR.Integration.Destination.Native.retained_with_subset
#print axioms MISR.Integration.Destination.Native.retained_after_cuts
#print axioms MISR.Integration.Destination.Native.buildOne
#print axioms MISR.Integration.Destination.Native.sumPerVersion
#print axioms MISR.Integration.Destination.Native.freshPoint
#print axioms MISR.Integration.Destination.Native.pending
#print axioms MISR.Integration.Destination.Native.destinationCuts
#print axioms MISR.Walk.Opened.Run.singleJump
#print axioms MISR.Walk.Opened.Run.turnBlock
#print axioms MISR.Integration.Destination.Native.Origin.uniqueBlock
#print axioms MISR.Integration.Destination.Native.gapSave
#print axioms MISR.Integration.Destination.Native.exposedSave
#print axioms MISR.Integration.Destination.Native.deletion
#print axioms MISR.Integration.Destination.Native.cutCharge
#print axioms MISR.Integration.Destination.Native.Realized.charge
#print axioms MISR.Integration.Destination.Native.Schedule.pay
#print axioms MISR.Integration.Destination.Native.Schedule.singleVersion
#print axioms MISR.Integration.Destination.Native.Schedule.lost_iff
#print axioms MISR.Integration.Destination.Native.Schedule.after_iff
#print axioms MISR.Integration.Destination.Native.Schedule.aggregate
#print axioms MISR.Integration.Destination.Native.Schedule.retained
#print axioms MISR.Integration.Destination.Native.gridCover
#print axioms MISR.Integration.Destination.Native.gridOrder
#print axioms MISR.Integration.Destination.Native.OrbitChart.suffixes
#print axioms MISR.Integration.Destination.Native.OrbitChart.build
#print axioms MISR.Integration.Destination.Native.paidFive
#print axioms MISR.Integration.Destination.Native.stoppedSix
#print axioms MISR.Integration.Destination.Native.totalSix
#print axioms MISR.Integration.Destination.Native.Schedule.fullBudget
#print axioms MISR.Integration.Destination.Native.Schedule.retainedFull
#print axioms MISR.Integration.Destination.Native.trackedBy
#print axioms MISR.Integration.Destination.Native.OrbitChart.endpoint
#print axioms MISR.Integration.Destination.Native.exactOpened
#print axioms MISR.Integration.Destination.Native.Realized.exact
#print axioms MISR.Integration.Destination.Native.Regression.endpoint
#check MISR.Integration.Destination.Native.destinationCuts
#check MISR.Integration.Destination.Native.OrbitChart.build
#check MISR.Integration.Destination.Native.Realized.exact
#check MISR.Integration.Destination.Native.deletion
#check MISR.Integration.Destination.Native.trackedBy
#check MISR.Integration.Destination.Native.Realized.charge
#check MISR.Integration.Destination.Native.Schedule.singleVersion
#check MISR.Integration.Destination.Native.Schedule.retainedFull
#check MISR.Integration.Destination.Native.Regression.endpoint
#print MISR.Integration.Destination.Native.Policy
#print MISR.Integration.Destination.Native.Origin
#print MISR.Integration.Destination.Native.OrbitChart
#print MISR.Integration.Destination.Native.Tracked
#print MISR.Integration.Destination.Native.Demand
#print MISR.Integration.Destination.Native.Schedule

#print axioms MISR.Walk.Overlay.Plan.Round.birth_swap
#print axioms MISR.Walk.Overlay.Plan.Round.birth_reverse
#print axioms MISR.Walk.Overlay.Plan.Round.birth_agree
#print axioms MISR.Walk.Overlay.Plan.Round.physicalStamp_return
#print axioms MISR.Walk.Overlay.Plan.Round.physicalStamp_swap
#print axioms MISR.Walk.Overlay.Plan.Round.birth_run
#print axioms MISR.Walk.Overlay.Plan.Round.birth_cycle
#print axioms MISR.Walk.Overlay.Plan.Round.birth_installed
#print axioms MISR.Walk.Overlay.Plan.Round.birth_versions
#print axioms MISR.Walk.Overlay.Plan.Round.birth_or_old
#print axioms MISR.Integration.Destination.Native.bornStamp
#print axioms MISR.Integration.Destination.Native.represented_iff_actual
#print axioms MISR.Integration.Destination.Native.ActualEdge.unique
#print axioms MISR.Integration.Destination.Native.ActualEdge.represented_iff
#print axioms MISR.Integration.Destination.Native.ActualEdge.transfer
#print axioms MISR.Integration.Destination.Native.sent_moved_iff
#print axioms MISR.Integration.Destination.Native.sent_carried
#print axioms MISR.Integration.Destination.Native.actual_birth
#print axioms MISR.Integration.Destination.Native.protected_sub_common
#print axioms MISR.Integration.Destination.Native.ActualEdge.inherited
#print axioms MISR.Integration.Destination.Native.actual_inherited_iff
#print axioms MISR.Integration.Destination.Native.exists_unique_actual
#print axioms MISR.Integration.Destination.Native.actual_simultaneous
#print axioms MISR.Integration.Destination.Native.Birth.prior_eq
#print axioms MISR.Integration.Destination.Native.Birth.prior_iff
#print axioms MISR.Integration.Destination.Native.Birth.pull_sent
#print axioms MISR.Integration.Destination.Native.Birth.CarriesEdge.swap
#print axioms MISR.Integration.Destination.Native.Birth.CarriesEdge.read
#print axioms MISR.Integration.Destination.Native.Birth.through_iff
#print axioms MISR.Integration.Destination.Native.Birth.CarriesEdge.image_iff
#print axioms MISR.Integration.Destination.Native.Birth.Survives.carries
#print axioms MISR.Integration.Destination.Native.Birth.Survives.retained
#print axioms MISR.Integration.Destination.Native.Birth.Survives.physical
#print axioms MISR.Integration.Destination.Native.Birth.through_swap
#print axioms MISR.Integration.Destination.Native.Birth.physical_agree
#print axioms MISR.Integration.Destination.Native.carryBook_legal
#print axioms MISR.Integration.Destination.Native.carryBook_native
#print axioms MISR.Integration.Destination.Native.Reindex.system
#print axioms MISR.Integration.Destination.Native.Reindex.family
#print axioms MISR.Integration.Destination.Native.Reindex.label
#print axioms MISR.Integration.Destination.Native.Reindex.last
#print axioms MISR.Integration.Destination.Native.Reindex.tile
#print axioms MISR.Integration.Destination.Native.Reindex.cut
#print axioms MISR.Integration.Destination.Native.Reindex.policy
#print axioms MISR.Integration.Destination.Native.reindexedTracked
#print axioms MISR.Integration.Destination.Native.reindexedTracked_iff
#print axioms MISR.Integration.Destination.Native.reindexedFitted
#print axioms MISR.Integration.Destination.Native.carryInstalled
#print axioms MISR.Integration.Destination.Native.reindexInstalled
#print axioms MISR.Integration.Destination.Native.installedPrimitive
#print axioms MISR.Integration.Destination.Native.Narrow.owner
#print axioms MISR.Integration.Destination.Native.born_narrow
#print axioms MISR.Integration.Destination.Native.Moving.span
#print axioms MISR.Integration.Destination.Native.no_origin
#print axioms MISR.Integration.Destination.Native.tracked_iff
#print axioms MISR.Integration.Destination.Native.opened_cold_iff
#print axioms MISR.Integration.Destination.Native.no_charge_if_tracked
#print axioms MISR.Integration.Destination.Native.scale_lt
#print axioms MISR.Integration.Destination.Native.Realized.turn_loss
#print axioms MISR.Integration.Destination.Native.Model.jumpTurn
#print axioms MISR.Integration.Destination.Native.Model.moves
#print axioms MISR.Integration.Destination.Native.Model.make
#print axioms MISR.Integration.Destination.Native.Model.Window.image
#print axioms MISR.Integration.Destination.Native.Model.Window.band
#print axioms MISR.Integration.Destination.Native.Model.Window.zeroIn
#print axioms MISR.Integration.Destination.Native.Model.Window.regular
#print axioms MISR.Integration.Destination.Native.Model.Window.moving
#print axioms MISR.Integration.Destination.Native.Model.Window.whole
#print axioms MISR.Integration.Destination.Native.Model.Window.opened
#print axioms MISR.Integration.Destination.Native.Model.Window.noGap
#print axioms MISR.Integration.Destination.Native.Model.Window.division
#print axioms MISR.Integration.Destination.Native.Model.Window.classified
#print axioms MISR.Integration.Destination.Native.Model.Window.regAll
#print axioms MISR.Integration.Destination.Native.Model.Window.atBase
#print axioms MISR.Integration.Destination.Native.Model.Window.narrow
#print axioms MISR.Integration.Destination.Native.Model.Window.first
#print axioms MISR.Integration.Destination.Native.Model.Window.protectedFirst
#print axioms MISR.Integration.Destination.Native.Model.Window.matchF
#print axioms MISR.Integration.Destination.Native.Model.Window.labelOne
#print axioms MISR.Integration.Destination.Native.Model.Window.permittedFirst
#print axioms MISR.Integration.Destination.Native.Model.Window.impossible
#print axioms MISR.Integration.Destination.Native.Model.Window.deleted
#print axioms MISR.Integration.Destination.Native.Model.Window.failedRecovery
#print axioms MISR.Integration.Destination.Native.Birth.noRebirth
#print axioms MISR.Integration.Destination.Native.Birth.update_old
#print axioms MISR.Integration.Destination.Native.Birth.new_pair
#print axioms MISR.Integration.Destination.Native.Birth.Trace.read
#print axioms MISR.Integration.Destination.Native.Birth.Visit.read
#print axioms MISR.Integration.Destination.Native.Birth.Visit.agree
#print axioms MISR.Integration.Destination.Native.Birth.Visit.paid
#print axioms MISR.Integration.Destination.Native.Birth.Visit.single
#print axioms MISR.Integration.Destination.Native.Birth.Visit.native_iff
#print axioms MISR.Integration.Destination.Native.Birth.Recordings.pay
#print axioms MISR.Integration.Destination.Native.Birth.Recordings.single
#print axioms MISR.Integration.Destination.Native.Birth.Recordings.lost_iff
#print axioms MISR.Integration.Destination.Native.Birth.Recordings.all_times
#print axioms MISR.Integration.Destination.Native.Birth.Recordings.retained
#print axioms MISR.Integration.Destination.Native.Birth.Trace.recover
#print axioms MISR.Integration.Destination.Native.Birth.Trace.stable
#print axioms MISR.Integration.Destination.Native.Birth.Snapshot.read
#print axioms MISR.Integration.Destination.Native.Birth.Snapshot.unique
#print axioms MISR.Integration.Destination.Native.Birth.extract_iff
#print axioms MISR.Integration.Destination.Native.Birth.risk_iff
#print axioms MISR.Integration.Destination.Native.Birth.automatic
#print axioms MISR.Integration.Destination.Native.Birth.automatic_retention
#print axioms MISR.Integration.Destination.Native.ActualEdge.tracking
#print axioms MISR.Integration.Destination.Native.Model.obstruction
#check MISR.Integration.Destination.Native.ActualEdge.unique
#check MISR.Integration.Destination.Native.ActualEdge.transfer
#check MISR.Integration.Destination.Native.Birth.Trace.read
#check MISR.Integration.Destination.Native.Birth.Trace.recover
#check MISR.Integration.Destination.Native.Birth.Trace.stable
#check MISR.Integration.Destination.Native.Birth.Visit.native_iff
#check MISR.Integration.Destination.Native.Birth.automatic
#check MISR.Integration.Destination.Native.Birth.automatic_retention
#check MISR.Integration.Destination.Native.no_origin
#check MISR.Integration.Destination.Native.ActualEdge.tracking
#check MISR.Integration.Destination.Native.Realized.turn_loss
#check MISR.Integration.Destination.Native.Model.Window.failedRecovery
#check MISR.Integration.Destination.Native.Model.obstruction
#print MISR.Integration.Destination.Native.ActualEdge
#print MISR.Integration.Destination.Native.Birth.Trace
#print MISR.Integration.Destination.Native.Birth.Start
#print MISR.Integration.Destination.Native.Birth.Snapshot.saw
#print MISR.Integration.Destination.Native.Birth.Risk
#print MISR.Integration.Destination.Native.Model.Requires
#print MISR.Integration.Destination.Native.NoMovingTurn
#print MISR.Integration.Destination.Native.Narrow

#print axioms MISR.Integration.Destination.Native.Mount.part0
#print axioms MISR.Integration.Destination.Native.Mount.atPin
#print axioms MISR.Integration.Destination.Native.Mount.unique
#print axioms MISR.Integration.Destination.Native.Mount.coordBetween
#print axioms MISR.Integration.Destination.Native.Mount.convex
#print axioms MISR.Integration.Destination.Native.Mount.baseTime
#print axioms MISR.Integration.Destination.Native.Mount.region_iff
#print axioms MISR.Integration.Destination.Native.Mount.region_unique
#print axioms MISR.Integration.Destination.Native.Mount.region_convex
#print axioms MISR.Integration.Destination.Native.Mount.reverseAuth
#print axioms MISR.Integration.Destination.Native.Mount.direct
#print axioms MISR.Integration.Destination.Native.Mount.turnAuth
#print axioms MISR.Integration.Destination.Native.Mount.rowAuth
#print axioms MISR.Integration.Destination.Native.Mount.rightTip
#print axioms MISR.Integration.Destination.Native.Mount.leftTip
#print axioms MISR.Integration.Destination.Native.Mount.regionArc
#print axioms MISR.Integration.Destination.Native.RunGlue.endPin
#print axioms MISR.Integration.Destination.Native.RunGlue.freeJump
#print axioms MISR.Integration.Destination.Native.RunGlue.samePin
#print axioms MISR.Integration.Destination.Native.RunGlue.grow
#print axioms MISR.Integration.Destination.Native.RunGlue.glue
#print axioms MISR.Integration.Destination.Native.glueRuns
#print axioms MISR.Integration.Destination.Native.Mount.turnInside
#print axioms MISR.Integration.Destination.Native.Mount.regionLift
#print axioms MISR.Integration.Destination.Native.Moving.rank
#print axioms MISR.Integration.Destination.Native.Compress.inside
#print axioms MISR.Integration.Destination.Native.Compress.either
#print axioms MISR.Integration.Destination.Native.Compress.subset
#print axioms MISR.Integration.Destination.Native.Compress.convex
#print axioms MISR.Integration.Destination.Native.Compress.block_eq
#print axioms MISR.Integration.Destination.Native.Compress.agree
#print axioms MISR.Integration.Destination.Native.Compress.order
#print axioms MISR.Integration.Destination.Native.Compress.chooseLabel
#print axioms MISR.Integration.Destination.Native.Compress.label_le
#print axioms MISR.Integration.Destination.Native.Compress.separated
#print axioms MISR.Integration.Destination.Native.Compress.genuine
#print axioms MISR.Integration.Destination.Native.firstTiles
#print axioms MISR.Integration.Destination.Native.zonePartition
#print axioms MISR.Integration.Destination.Native.Short.forward
#print axioms MISR.Integration.Destination.Native.Short.reverse
#print axioms MISR.Integration.Destination.Native.Short.step
#print axioms MISR.Integration.Destination.Native.Short.pay_hits
#print axioms MISR.Integration.Destination.Native.Short.count
#print axioms MISR.Integration.Destination.Native.shortLift
#print axioms MISR.Integration.Destination.Native.adjacentTile
#print axioms MISR.Integration.Destination.Native.commonTile
#print axioms MISR.Integration.Destination.Native.Mount.saveArc
#print axioms MISR.Integration.Destination.Native.Mount.save
#print axioms MISR.Integration.Destination.Native.Mount.subdivision
#print axioms MISR.Integration.Destination.Native.pieces_le
#print axioms MISR.Integration.Destination.Native.moving_phases
#print axioms MISR.Integration.Destination.Native.choosePhase
#print axioms MISR.Integration.Destination.Native.phaseSplit
#print axioms MISR.Integration.Destination.Native.Model.makeLeading
#print axioms MISR.Integration.Destination.Native.Model.Window.lower
#print axioms MISR.Integration.Destination.Native.Model.Window.arcSide
#print axioms MISR.Integration.Destination.Native.Model.Window.edgeSide
#print axioms MISR.Integration.Destination.Native.Model.Window.conflict
#print axioms MISR.Integration.Destination.Native.Model.Window.short
#print axioms MISR.Integration.Destination.Native.Model.Window.clipCell
#print axioms MISR.Integration.Destination.Native.Model.Window.onePiece
#print axioms MISR.Integration.Destination.Native.Model.Window.clipRel
#print axioms MISR.Integration.Destination.Native.Model.Window.clipSave
#print axioms MISR.Integration.Destination.Native.Model.Window.clipLift
#print axioms MISR.Integration.Destination.Native.Model.Window.fixedFirst
#print axioms MISR.Integration.Destination.Native.Model.clippedRecovery
#print axioms MISR.Integration.Destination.Native.Model.Window.phaseRepair
#print axioms MISR.Integration.Destination.Native.Moving.triples
#print axioms MISR.Integration.Destination.Native.shrink
#print axioms MISR.Integration.Destination.Native.phasePathLift
#print axioms MISR.Integration.Destination.Native.phaseScreenLift
#print axioms MISR.Integration.Destination.Native.phaseSealedLift
#print axioms MISR.Integration.Destination.Native.Fresh.buildOne
#print axioms MISR.Integration.Destination.Native.Fresh.freshPoint
#print axioms MISR.Integration.Destination.Native.Fresh.pending
#print axioms MISR.Integration.Destination.Native.Fresh.destinationCuts
#print axioms MISR.Integration.Destination.Native.Fresh.Realized.save
#print axioms MISR.Integration.Destination.Native.Fresh.Realized.saveActual
#print axioms MISR.Integration.Destination.Native.Fresh.Realized.exposed
#print axioms MISR.Walk.Overlay.Plan.Round.stepLink
#print axioms MISR.Walk.Overlay.Plan.Round.addrBetween
#print axioms MISR.Walk.Overlay.Plan.Round.mounted_cycle
#print axioms MISR.Walk.Overlay.Plan.Round.mounted_installed
#print axioms MISR.Walk.Overlay.Plan.Round.mounted_or_old
#print axioms MISR.Walk.Overlay.Plan.Round.mounted_rebuild
#print axioms MISR.Walk.Overlay.Plan.Round.marked_alignment
#print axioms MISR.Walk.Overlay.Plan.Round.marked_run
#print axioms MISR.Walk.Overlay.Plan.Round.marked_authorized_iff
#print axioms MISR.Walk.Overlay.Plan.Round.marked_birth_iff
#print axioms MISR.Walk.Overlay.Plan.Round.packed_authorization
#print axioms MISR.Integration.Destination.Native.Fresh.destinationPhases
#print axioms MISR.Integration.Destination.Native.certified_choice
#print axioms MISR.Integration.Destination.Native.recertify
#print axioms MISR.Walk.Overlay.Plan.Round.packed_supplies
#print axioms MISR.Walk.Overlay.Plan.Round.packed_phases
#check MISR.Integration.Destination.Native.moving_phases
#check MISR.Integration.Destination.Native.Mount.subdivision
#check MISR.Integration.Destination.Native.Fresh.destinationPhases
#check MISR.Integration.Destination.Native.Model.clippedRecovery
#check MISR.Integration.Destination.Native.Model.Window.phaseRepair
#check MISR.Integration.Destination.Native.Fresh.Realized.saveActual
#check MISR.Integration.Destination.Native.Fresh.Realized.exposed
#check MISR.Integration.Destination.Native.recertify
#check MISR.Walk.Overlay.Plan.Round.packed_authorization
#check MISR.Walk.Overlay.Plan.Round.packed_phases
#check MISR.Walk.Overlay.Plan.Round.mounted_rebuild
#check MISR.Walk.Overlay.Plan.Round.packed_supplies
#print MISR.Integration.Destination.Native.Mount
#print MISR.Integration.Destination.Native.Authorized
#print MISR.Integration.Destination.Native.Fresh.SavesReturns
#print MISR.Integration.Destination.Native.PhasePolicy


#print MISR.Integration.Global.FiniteInstallation
#check MISR.Integration.Global.real_of_finite
#check MISR.Statement.of_finite
#print MISR.Statement.Target
#check MISR.Integration.Global.Landing.Prepared.carved
#check MISR.Integration.Global.Landing.Prepared.first_ledger
#check MISR.Integration.Destination.Native.Render.FreshPage.residue
#check MISR.Integration.Destination.Native.Render.FreshPage.seeds
#check MISR.Integration.Global.Landing.Prepared.contract
#check MISR.Integration.Destination.Native.Render.carve
#check MISR.Integration.Destination.Native.Reseal.advance
#check MISR.Integration.Destination.Native.Reseal.next_input
#check MISR.Integration.Destination.Native.Reseal.Chart.exact_boundary
#check MISR.Walk.Overlay.Plan.Round.marked_mixed
#print axioms MISR.Integration.Destination.Native.Stamp.Links.orient
#print axioms MISR.Integration.Destination.Native.Stamp.Links.unique
#print axioms MISR.Integration.Destination.Native.Stamp.Links.inverse_unique
#print axioms MISR.Integration.Destination.Native.Stamp.Links.moved_iff
#print axioms MISR.Integration.Destination.Native.Stamp.backAt_iff
#print axioms MISR.Integration.Destination.Native.Stamp.push_eq
#print axioms MISR.Integration.Destination.Native.Stamp.push_iff
#print axioms MISR.Integration.Destination.Native.Stamp.Reads.push
#print axioms MISR.Integration.Destination.Native.Stamp.Reads.charged_iff
#print axioms MISR.Integration.Destination.Native.Stamp.push_change
#print axioms MISR.Integration.Destination.Native.Stamp.actual_step
#print axioms MISR.Integration.Destination.Native.Stamp.actual_change
#print axioms MISR.Integration.Destination.Native.Stamp.Connected.append
#print axioms MISR.Integration.Destination.Native.Stamp.Connected.orient
#print axioms MISR.Integration.Destination.Native.Stamp.Connected.agrees
#print axioms MISR.Integration.Destination.Native.Stamp.Connected.read
#print axioms MISR.Integration.Destination.Native.Stamp.Connected.same_origin
#print axioms MISR.Integration.Destination.Native.Stamp.Connected.move_iff
#print axioms MISR.Integration.Destination.Native.Stamp.Connected.relay
#print axioms MISR.Integration.Destination.Native.Stamp.PanelChain.relay
#print axioms MISR.Integration.Destination.Native.Stamp.PanelChain.physical
#print axioms MISR.Integration.Destination.Native.Stamp.PanelChain.connect
#print axioms MISR.Integration.Destination.Native.Stamp.PanelChain.persists
#print axioms MISR.Integration.Destination.Native.Stamp.PanelChain.functional
#print axioms MISR.Integration.Destination.Native.Stamp.permits_orient
#print axioms MISR.Integration.Destination.Native.Stamp.PanelChain.authorized
#print axioms MISR.Walk.Overlay.Plan.Round.panelTest
#print axioms MISR.Walk.Overlay.Plan.Round.packed_panel_test
#print axioms MISR.Integration.Destination.Native.Reseal.compose
#print axioms MISR.Integration.Destination.Native.Reseal.physical
#print axioms MISR.Integration.Destination.Native.Reseal.composeWord
#print axioms MISR.Integration.Destination.Native.Reseal.factorWord
#print axioms MISR.Integration.Destination.Native.Reseal.sent_unique
#print axioms MISR.Integration.Destination.Native.Reseal.unitWord
#print axioms MISR.Integration.Destination.Native.Reseal.History.panel
#print axioms MISR.Integration.Destination.Native.Reseal.History.trace
#print axioms MISR.Integration.Destination.Native.Reseal.Trace.domain
#print axioms MISR.Integration.Destination.Native.Reseal.Trace.moving
#print axioms MISR.Integration.Destination.Native.Reseal.Trace.part_eq
#print axioms MISR.Integration.Destination.Native.Reseal.Trace.arc_back
#print axioms MISR.Integration.Destination.Native.Reseal.Trace.back_edge
#print axioms MISR.Integration.Destination.Native.Reseal.Trace.arc_fwd
#print axioms MISR.Integration.Destination.Native.Reseal.Trace.fwd_edge
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.ordinal_pin
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.endpoint
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.jump
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.marked
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.authorized_iff
#print axioms MISR.Integration.Destination.Native.Stamp.geometry
#print axioms MISR.Integration.Destination.Native.Stamp.connected
#print axioms MISR.Integration.Destination.Native.Stamp.actualSent
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.panel_authorized
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.panel_marked
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.panel_residue
#print axioms MISR.Walk.Overlay.Plan.Round.marked_chart
#print axioms MISR.Integration.Destination.Native.Stamp.project
#print axioms MISR.Walk.Overlay.Plan.Round.marked_mixed
#print axioms MISR.Walk.Overlay.Plan.Round.mounted_test
#print axioms MISR.Integration.Destination.Native.Render.only
#print axioms MISR.Integration.Destination.Native.Render.path_read
#print axioms MISR.Integration.Destination.Native.Render.path_reverse
#print axioms MISR.Integration.Destination.Native.Render.path_sub
#print axioms MISR.Integration.Destination.Native.Render.paired
#print axioms MISR.Integration.Destination.Native.Render.left_stop
#print axioms MISR.Integration.Destination.Native.Render.right_stop
#print axioms MISR.Integration.Destination.Native.Render.complete_forward
#print axioms MISR.Integration.Destination.Native.Render.index_le
#print axioms MISR.Integration.Destination.Native.Render.index_inv
#print axioms MISR.Integration.Destination.Native.Render.read_vertex
#print axioms MISR.Integration.Destination.Native.Render.read_copy
#print axioms MISR.Integration.Destination.Native.Render.read_complete
#print axioms MISR.Integration.Destination.Native.Render.select
#print axioms MISR.Integration.Destination.Native.Render.at_index
#print axioms MISR.Integration.Destination.Native.Render.located
#print axioms MISR.Integration.Destination.Native.Render.row_iff
#print axioms MISR.Integration.Destination.Native.Render.read_time
#print axioms MISR.Integration.Destination.Native.Render.row_band
#print axioms MISR.Integration.Destination.Native.Render.valid
#print axioms MISR.Integration.Destination.Native.Render.units_finite
#print axioms MISR.Integration.Destination.Native.Render.unit_iff
#print axioms MISR.Integration.Destination.Native.Render.units_sum
#print axioms MISR.Integration.Destination.Native.Render.tiling
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.pins
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.decode_unique
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.recover
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.exact_boundary
#print axioms MISR.Integration.Destination.Native.Intact.both_ports
#print axioms MISR.Integration.Destination.Native.Intact.base_equiv
#print axioms MISR.Integration.Destination.Native.Intact.base_times
#print axioms MISR.Integration.Destination.Native.Intact.step_iff
#print axioms MISR.Integration.Destination.Native.Intact.row_sent
#print axioms MISR.Integration.Destination.Native.Intact.row_equiv
#print axioms MISR.Integration.Destination.Native.Intact.at_copy
#print axioms MISR.Integration.Destination.Native.Intact.mate_flip
#print axioms MISR.Integration.Destination.Native.Intact.copy_equiv
#print axioms MISR.Integration.Destination.Native.Intact.image_iff
#print axioms MISR.Integration.Destination.Native.Intact.edge_iff
#print axioms MISR.Integration.Destination.Native.Intact.restrict_base
#print axioms MISR.Integration.Destination.Native.Intact.restrict_edge
#print axioms MISR.Integration.Destination.Native.Intact.guard_iff
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.read_iff
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.read_carried
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.identity
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.table_one
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.carry_iff
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.invert
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.panel_iff
#print axioms MISR.Integration.Destination.Native.Reseal.first_table
#print axioms MISR.Integration.Destination.Native.Reseal.first_stored
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.projection
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.full_one
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.full_iff
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.initialAvailable
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.panel_full
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.birthTileLegal
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.birthTileLift
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.birthTileSave
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.reopen
#print axioms MISR.Integration.Destination.Native.Reseal.joined_after
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.composite_broken
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.gap_count
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.gap
#print axioms MISR.Integration.Destination.Native.Reseal.refine_window
#print axioms MISR.Integration.Destination.Native.Reseal.refinement
#print axioms MISR.Integration.Destination.Native.Reseal.pathLift
#print axioms MISR.Integration.Destination.Native.Reseal.cycleLift
#print axioms MISR.Integration.Destination.Native.Reseal.layerLift
#print axioms MISR.Integration.Destination.Native.Reseal.FullSlot.available
#print axioms MISR.Integration.Destination.Native.Reseal.storage
#print axioms MISR.Integration.Destination.Native.Reseal.nextAtlas
#print axioms MISR.Integration.Destination.Native.Reseal.pairs_fwd
#print axioms MISR.Integration.Destination.Native.Render.coverage
#print axioms MISR.Integration.Destination.Native.Render.Layout.apart
#print axioms MISR.Integration.Destination.Native.Render.Layout.rings
#print axioms MISR.Integration.Destination.Native.Render.Layout.off
#print axioms MISR.Integration.Destination.Native.Render.Layout.away
#print axioms MISR.Integration.Destination.Native.Render.Layout.domain
#print axioms MISR.Integration.Destination.Native.Render.Layout.slot_bound
#print axioms MISR.Integration.Destination.Native.Render.Layout.paths
#print axioms MISR.Integration.Destination.Native.Render.recover_start
#print axioms MISR.Integration.Destination.Native.Render.start_band
#print axioms MISR.Integration.Destination.Native.Render.ReturnData.at_start
#print axioms MISR.Integration.Destination.Native.Render.ReturnData.maps
#print axioms MISR.Integration.Destination.Native.Render.ReturnData.regular
#print axioms MISR.Integration.Destination.Native.Render.ReturnData.touch
#print axioms MISR.Integration.Destination.Native.Mount.coordBetweenClip
#print axioms MISR.Integration.Destination.Native.Mount.baseTimeClip
#print axioms MISR.Integration.Destination.Native.Mount.region_iffClip
#print axioms MISR.Integration.Destination.Native.Mount.region_uniqueClip
#print axioms MISR.Integration.Destination.Native.Mount.region_convexClip
#print axioms MISR.Integration.Destination.Native.Mount.regionArcClip
#print axioms MISR.Integration.Destination.Native.Mount.regionLiftClip
#print axioms MISR.Integration.Destination.Native.Truncated.rank
#print axioms MISR.Integration.Destination.Native.firstTilesClip
#print axioms MISR.Integration.Destination.Native.zonePartitionClip
#print axioms MISR.Integration.Destination.Native.adjacentTileClip
#print axioms MISR.Integration.Destination.Native.commonTileClip
#print axioms MISR.Integration.Destination.Native.Short.forwardClip
#print axioms MISR.Integration.Destination.Native.Short.reverseClip
#print axioms MISR.Integration.Destination.Native.Short.stepClip
#print axioms MISR.Integration.Destination.Native.Short.countClip
#print axioms MISR.Integration.Destination.Native.shortLiftClip
#print axioms MISR.Integration.Destination.Native.Mount.subdivisionClip
#print axioms MISR.Integration.RealPL.core_subset
#print axioms MISR.Integration.RealPL.core_closed
#print axioms MISR.Integration.RealPL.core_fixed
#print axioms MISR.Integration.RealPL.core_interval
#print axioms MISR.Integration.RealPL.escapes_iff
#print axioms MISR.Integration.RealPL.escapes_eq
#print axioms MISR.Integration.RealPL.core_fringe
#print axioms MISR.Integration.RealPL.CoreFringe.at_point
#print axioms MISR.Integration.RealPL.CoreFringe.unique
#print axioms MISR.Integration.RealPL.CoreFringe.moving
#print axioms MISR.Integration.RealPL.trim_core
#print axioms MISR.Integration.Destination.Native.Render.BeforeTrim.at_start
#print axioms MISR.Integration.Destination.Native.Render.BeforeTrim.maps
#print axioms MISR.Integration.Destination.Native.Render.BeforeTrim.regular
#print axioms MISR.Integration.Destination.Native.Render.readFull
#print axioms MISR.Integration.Destination.Native.Render.before_of_full
#print axioms MISR.Integration.Destination.Native.Render.primitive_ends
#print axioms MISR.Integration.Destination.Native.Render.before_of_ends
#print axioms MISR.Integration.Destination.Native.Render.times
#print axioms MISR.Integration.Destination.Native.Render.closed_center
#print axioms MISR.Integration.Destination.Native.Render.center_available
#print axioms MISR.Integration.Destination.Native.Render.border
#print axioms MISR.Integration.Destination.Native.Render.cover
#print axioms MISR.Integration.Destination.Native.Render.carve
#print axioms MISR.Integration.Destination.Native.Render.next_common
#print axioms MISR.Integration.Destination.Native.Render.before_installed
#print axioms MISR.Integration.Destination.Native.Render.BeforeTrim.Exact.uncut
#print axioms MISR.Integration.Destination.Native.Render.BeforeTrim.Exact.uncut_rev
#print axioms MISR.Integration.Destination.Native.Render.BeforeTrim.Exact.carve_loss
#print axioms MISR.Integration.Destination.Native.Render.HasEnds.orient
#print axioms MISR.Integration.Destination.Native.Reseal.Stored.guard_required
#print axioms MISR.Walk.Overlay.Plan.Round.loop_source
#print axioms MISR.Walk.Overlay.Plan.Round.slot_preserved
#print axioms MISR.Integration.Destination.Native.Reseal.primitive_available
#print axioms MISR.Integration.Destination.Native.Reseal.strip_cap
#print axioms MISR.Integration.Destination.Native.Reseal.cost
#print axioms MISR.Integration.Destination.Native.Reseal.Limit.pack
#print axioms MISR.Integration.install_resealed
#print axioms MISR.Integration.Election.transpose
#print axioms MISR.Integration.Election.aggregate
#print axioms MISR.Integration.Election.vote
#print axioms MISR.Integration.Election.average
#print axioms MISR.Integration.Election.unique
#print axioms MISR.Integration.Election.classify
#print axioms MISR.Integration.Election.Sample.outside
#print axioms MISR.Integration.Election.Sample.first
#print axioms MISR.Integration.Election.Sample.ordering
#print axioms MISR.Integration.Election.Trims.trim_charge
#print axioms MISR.Integration.Election.Trims.simultaneous
#print axioms MISR.Integration.Destination.Native.Reseal.pairs_rev
#print axioms MISR.Integration.Destination.Native.Reseal.protected_sub
#print axioms MISR.Integration.Destination.Native.Reseal.pairs
#print axioms MISR.Integration.Destination.Native.Reseal.prepare
#print axioms MISR.Integration.Destination.Native.Reseal.buildOne
#print axioms MISR.Integration.Destination.Native.Reseal.freshPoint
#print axioms MISR.Integration.Destination.Native.Reseal.pending
#print axioms MISR.Integration.Destination.Native.Reseal.destinationCuts
#print axioms MISR.Integration.Destination.Native.Reseal.Realized.save
#print axioms MISR.Integration.Destination.Native.Reseal.Realized.saveActual
#print axioms MISR.Integration.Destination.Native.Reseal.Realized.exposed
#print axioms MISR.Integration.Destination.Native.Reseal.advance
#print axioms MISR.Integration.Destination.Native.Reseal.Stationary.guard_edge
#print axioms MISR.Integration.Destination.Native.Reseal.fixed_gap
#print axioms MISR.Integration.Destination.Native.Reseal.fixed_image
#print axioms MISR.Integration.Global.advance_spine_charge
#print axioms MISR.Integration.Global.Paid.bound
#print axioms MISR.Integration.Global.loss_add
#print axioms MISR.Integration.Global.loaded
#print axioms MISR.Integration.Global.reserve_room
#print axioms MISR.Integration.Global.carry
#print axioms MISR.Integration.Global.Local.powers
#print axioms MISR.Integration.Global.stopped_depth
#print axioms MISR.Integration.Global.frame
#print axioms MISR.Integration.Global.choose
#print axioms MISR.Integration.Global.first_stop
#print axioms MISR.Integration.Global.Local.scales
#print axioms MISR.Integration.Global.linear
#print axioms MISR.Integration.Global.real
#print axioms MISR.Integration.Global.panel_discard
#print axioms MISR.Integration.Global.reserve_count
#print axioms MISR.Integration.Global.paid_of_causes
#print axioms MISR.Integration.Global.Scene.present_protected
#print axioms MISR.Integration.Global.Scene.source
#print axioms MISR.Integration.Global.Scene.vertex_cost
#print axioms MISR.Integration.Global.initial_scene
#print axioms MISR.Integration.Global.initial_state
#print axioms MISR.Integration.Global.FrameData.present_protected
#print axioms MISR.Integration.Global.FrameData.source
#print axioms MISR.Integration.Global.FrameData.vertex_cost
#print axioms MISR.Integration.Global.initial_frame
#print axioms MISR.Integration.Global.arrive
#print axioms MISR.Integration.Global.Landing.broad
#print axioms MISR.Integration.Global.Landing.allowance
#print axioms MISR.Integration.Global.atlas_exact
#print axioms MISR.Integration.Global.hot_safe
#print axioms MISR.Integration.Global.atlas_safe
#print axioms MISR.Integration.Global.Landing.before
#print axioms MISR.Integration.Global.Landing.images
#print axioms MISR.Integration.Global.Landing.born
#print axioms MISR.Integration.Global.Landing.live_chart
#print axioms MISR.Integration.Global.Landing.live_cap
#print axioms MISR.Integration.RealPL.of_piecewise
#print axioms MISR.Integration.RealPL.of_clock
#print axioms MISR.Integration.RealPL.entire
#print axioms MISR.Integration.RealPL.complete
#print axioms MISR.Integration.RealPL.signed
#print axioms MISR.Integration.RealPL.signed_pair
#print axioms MISR.Integration.RealPL.signed_rows
#print axioms MISR.Integration.RealPL.row_clock
#print axioms MISR.Integration.RealPL.row_pl
#print axioms MISR.Integration.RealPL.path_pl
#print axioms MISR.Integration.RealPL.recover_spec
#print axioms MISR.Integration.RealPL.recover_level
#print axioms MISR.Integration.RealPL.first_eq
#print axioms MISR.Integration.RealPL.first_pl
#print axioms MISR.Integration.RealPL.any
#print axioms MISR.Integration.RealPL.row
#print axioms MISR.Integration.RealPL.covered
#print axioms MISR.Integration.RealPL.touches
#print axioms MISR.Integration.RealPL.pathOnly
#print axioms MISR.Integration.RealPL.primitive
#print axioms MISR.Integration.RealPL.offer
#print axioms MISR.Integration.RealPL.live
#print axioms MISR.Integration.RealPL.indices
#print axioms MISR.Integration.RealPL.size
#print axioms MISR.Integration.RealPL.rows
#print axioms MISR.Integration.RealPL.arc_pl
#print axioms MISR.Integration.RealPL.arc_clock
#print axioms MISR.Integration.RealPL.canonical
#print axioms MISR.Integration.RealPL.allOffers
#print axioms MISR.Integration.RealPL.full
#print axioms MISR.Integration.RealPL.realized
#print axioms MISR.Integration.Global.Landing.prepare
#print axioms MISR.Integration.Global.Landing.arrive_prepared
#print axioms MISR.Integration.Global.Landing.prior_sub
#print axioms MISR.Integration.Global.Landing.fresh_sub
#print axioms MISR.Integration.Global.Landing.signs
#print axioms MISR.Integration.Global.Landing.Prepared.legs
#print axioms MISR.Integration.Global.Landing.Prepared.rows
#print axioms MISR.Integration.Global.Landing.Prepared.bounded
#print axioms MISR.Integration.Global.Landing.Prepared.charts
#print axioms MISR.Integration.Global.Landing.Prepared.actual_iff
#print axioms MISR.Integration.Global.Landing.Prepared.actual
#print axioms MISR.Integration.Global.Landing.Prepared.returning
#print axioms MISR.Integration.Global.Landing.Prepared.plain
#print axioms MISR.Integration.Global.Landing.mem_freshIds
#print axioms MISR.Integration.Global.Landing.freshId_count
#print axioms MISR.Integration.Global.Landing.Hit.active
#print axioms MISR.Integration.Global.Landing.Hit.rod_unique
#print axioms MISR.Integration.Global.Landing.Hit.identify
#print axioms MISR.Integration.Global.Landing.Hit.unique
#print axioms MISR.Integration.Global.Landing.mem_marks
#print axioms MISR.Integration.Global.Landing.hit_mem
#print axioms MISR.Integration.Global.Landing.marks_bound
#print axioms MISR.Integration.Global.Landing.Prepared.hit_actual
#print axioms MISR.Integration.Global.Landing.witnessed_mem
#print axioms MISR.Integration.Global.Landing.Prepared.contract
#print axioms MISR.Integration.Election.tally_split
#print axioms MISR.Integration.Election.tally_union
#print axioms MISR.Integration.Election.tally_sub
#print axioms MISR.Integration.Election.Sample.parts
#print axioms MISR.Integration.Election.Sample.account
#print axioms MISR.Integration.Global.Landing.Prepared.costed
#print axioms MISR.Integration.Destination.Native.Render.new_page
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.touch
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.clock
#print axioms MISR.Integration.Destination.Native.Render.at_most_one
#print axioms MISR.Integration.Destination.Native.Render.uniform
#print axioms MISR.Integration.Global.FrameData.height
#print axioms MISR.Integration.Global.FrameData.count
#print axioms MISR.Integration.Global.FrameData.certified
#print axioms MISR.Integration.Global.FrameData.sweep
#print axioms MISR.Integration.Global.Work.growth
#print axioms MISR.Integration.Global.Work.surviving
#print axioms MISR.Integration.Global.Work.paid
#print axioms MISR.Integration.Global.Installation.powers
#print axioms MISR.Integration.Global.Installation.scales
#print axioms MISR.Integration.Global.linear_of_installation
#print axioms MISR.Integration.Global.real_of_installation
#print axioms MISR.Integration.Global.Landing.Images.lists
#print axioms MISR.Integration.Global.dormant
#print axioms MISR.Integration.Global.of_active
#print axioms MISR.Integration.Global.real_of_active
#print axioms MISR.Integration.Global.Work.step
#print axioms MISR.Integration.Global.Landing.Images.growth
#print axioms MISR.Integration.Global.Landing.Images.inherited
#print axioms MISR.Integration.Global.exposed_card
#print axioms MISR.Integration.Global.immediate
#print axioms MISR.Integration.Global.sparse
#print axioms MISR.Integration.Global.demand_of_birth
#print axioms MISR.Integration.Global.exposure_split
#print axioms MISR.Integration.Global.sparse_births
#print axioms MISR.Integration.Global.immediate_births
#print axioms MISR.Integration.Global.PreparedStep.advance
#print axioms MISR.Integration.Global.PreparedStep.powers
#print axioms MISR.Integration.Global.PreparedStep.scales
#print axioms MISR.Integration.Global.linear_of_prepared
#print axioms MISR.Integration.Global.real_of_prepared
#print axioms MISR.Integration.Global.active_implies_prepared
#print axioms MISR.Integration.Global.supported_bar
#print axioms MISR.Integration.Global.Landing.real_hit
#print axioms MISR.Integration.Global.Landing.fresh_test
#print axioms MISR.Integration.Global.Landing.births_eq
#print axioms MISR.Integration.Global.Landing.physical_demand
#print axioms MISR.Integration.Global.Landing.Prepared.carved
#print axioms MISR.Integration.Election.by_ticket
#print axioms MISR.Integration.Election.restrict_count
#print axioms MISR.Integration.Election.Sample.drop_count
#print axioms MISR.Integration.Global.Landing.Prepared.first_ledger
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.endpoints
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.seeds
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.residue
#print axioms MISR.Integration.Destination.Native.Intact.base_at
#print axioms MISR.Integration.Destination.Native.Intact.backward
#print axioms MISR.Integration.Destination.Native.Intact.between
#print axioms MISR.Integration.Destination.Native.Intact.backward_at
#print axioms MISR.Integration.Destination.Native.Intact.row_time
#print axioms MISR.Integration.Destination.Native.Intact.row_intervals
#print axioms MISR.Integration.Destination.Native.Intact.from_tests
#print axioms MISR.Integration.Destination.Native.Intact.old_level
#print axioms MISR.Integration.Destination.Native.Intact.coord_inj
#print axioms MISR.Integration.Destination.Native.Intact.coord_interval
#print axioms MISR.Integration.Destination.Native.Intact.address_iff
#print axioms MISR.Integration.Destination.Native.Intact.base_of_time
#print axioms MISR.Integration.Destination.Native.Intact.base_live
#print axioms MISR.Integration.Destination.Native.Intact.back_eq
#print axioms MISR.Integration.Destination.Native.Intact.round_trip
#print axioms MISR.Integration.Destination.Native.Intact.address_order
#print axioms MISR.Integration.Destination.Native.Intact.row_at_address
#print axioms MISR.Integration.Destination.Native.Intact.step_address
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.address_interval
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.address_orientation
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.address_return
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.addressed_ports
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.addressed_edge
#print axioms MISR.Integration.Destination.Native.Reseal.Chart.addressed_guard
#print axioms MISR.Integration.Election.Sample.point_copy
#print axioms MISR.Integration.Election.Sample.ordinary_installed
#print axioms MISR.Integration.Election.Sample.interior_installed
#print axioms MISR.Integration.Election.Sample.lost_pending
#print axioms MISR.Integration.Destination.Native.Render.orbit_through
#print axioms MISR.Integration.Destination.Native.Render.closed_orbit
#print axioms MISR.Integration.Destination.Native.Render.first_orbit
#print axioms MISR.Integration.Destination.Native.Render.isolated_turn
#print axioms MISR.Integration.Destination.Native.Render.clipped_width
#print axioms MISR.Integration.Destination.Native.Render.regular_clipped
#print axioms MISR.Integration.Destination.Native.Render.ReturnData.no_clipped
#print axioms MISR.Integration.Destination.Native.Render.ReturnData.two_turns
#print axioms MISR.Integration.Destination.Native.Render.ReturnData.no_short_graph
#print axioms MISR.Integration.Destination.Native.Reseal.Realized.again
#print axioms MISR.Integration.Destination.Native.Reseal.next_input
#print axioms MISR.Integration.Destination.Native.Render.Layout.inj
#print axioms MISR.Integration.Destination.Native.Render.Layout.lookup_at
#print axioms MISR.Integration.Destination.Native.Render.Stage.cost
#print axioms MISR.Integration.Destination.Native.Render.Stage.present_iff
#print axioms MISR.Integration.Destination.Native.Render.Layout.count
#print axioms MISR.Integration.Destination.Native.Render.Stage.list_cost
#print axioms MISR.Integration.Destination.Native.Render.Stage.safe_iff
#print axioms MISR.Integration.Destination.Native.Render.CountsFrom.drawings
#print axioms MISR.Integration.Destination.Native.Render.installation
#print axioms MISR.Integration.Destination.Native.Render.path_of_read
#print axioms MISR.Integration.Destination.Native.Render.starting_preserves
#print axioms MISR.Integration.Global.prepared_of_finite
#print axioms MISR.Integration.Global.real_of_finite
#print axioms MISR.Statement.regular_iff
#print axioms MISR.Statement.trees
#print axioms MISR.Statement.target_iff
#print axioms MISR.Statement.of_finite

#check MISR.Statement.of_deferred
#print MISR.Integration.Global.DeferredInstallation
#print MISR.Integration.Global.RenderedWork
#print axioms MISR.Integration.Global.Landing.tightBroad
#print axioms MISR.Integration.Global.Landing.tightAllowance
#print axioms MISR.Integration.Global.RenderedWork.growth
#print axioms MISR.Integration.Global.RenderedWork.step
#print axioms MISR.Integration.Global.DeferredStep.advance
#print axioms MISR.Integration.Global.DeferredStep.powers
#print axioms MISR.Integration.Global.DeferredStep.scales
#print axioms MISR.Integration.Global.linear_of_deferred
#print axioms MISR.Integration.Global.real_of_deferred
#print axioms MISR.Statement.of_deferred
#print axioms MISR.Integration.Global.deferred_size
#print axioms MISR.Integration.Global.defer_of_finite

-- BEGIN deferred proof checks
example : MISR.Integration.EpsilonDissection := MISR.Integration.strengthened_segment_dissection
example : MISR.Integration.RealEpsilonDissection := MISR.Integration.strengthened_segment_dissection_real
#check MISR.Integration.Global.deferred
example : MISR.Integration.Global.DeferredInstallation := MISR.Integration.Global.deferred
#check MISR.Statement.segment_dissection
example : MISR.Statement.Target := MISR.Statement.segment_dissection
#print axioms MISR.Integration.Destination.Native.Render.birthReserve_hit
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.owner
#print axioms MISR.Integration.Destination.Native.Render.BeforeTrim.Exact.stationary
#print axioms MISR.Integration.Destination.Native.Render.primitive_fixed
#print axioms MISR.Integration.Destination.Native.Render.treatment_of_display
#print axioms MISR.Integration.Destination.Native.Render.internal_page
#print axioms MISR.Integration.Destination.Native.Render.reserve_hit
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.uncut_adj
#print axioms MISR.Integration.Destination.Native.Render.copied_not_new
#print axioms MISR.Integration.Iteration.sum_push
#print axioms MISR.Integration.Iteration.bill
#print axioms MISR.Integration.Iteration.Norm.conv
#print axioms MISR.Integration.Iteration.Norm.inside
#print axioms MISR.Integration.Iteration.Norm.onto
#print axioms MISR.Integration.Iteration.Norm.same
#print axioms MISR.Integration.Iteration.Norm.first
#print axioms MISR.Integration.Iteration.Norm.any
#print axioms MISR.Integration.Iteration.Norm.row
#print axioms MISR.Integration.Iteration.Norm.covered
#print axioms MISR.Integration.Iteration.Norm.touches
#print axioms MISR.Integration.Iteration.Norm.pathOnly
#print axioms MISR.Integration.Iteration.Norm.primitive
#print axioms MISR.Integration.Iteration.Norm.offer
#print axioms MISR.Integration.Iteration.Norm.live
#print axioms MISR.Integration.Iteration.Norm.indices
#print axioms MISR.Integration.Iteration.Norm.size
#print axioms MISR.Integration.Iteration.Norm.total
#print axioms MISR.Integration.Iteration.Norm.allOffers
#print axioms MISR.Integration.Iteration.PendingFrame.bounded
#print axioms MISR.Integration.Iteration.PendingFrame.rows
#print axioms MISR.Integration.Iteration.PendingFrame.charts
#print axioms MISR.Integration.Iteration.PendingFrame.hit_mem
#print axioms MISR.Integration.Iteration.PendingFrame.actual
#print axioms MISR.Integration.Iteration.State.forget_injective
#print axioms MISR.Integration.Iteration.State.source
#print axioms MISR.Integration.Iteration.State.locate
#print axioms MISR.Integration.Iteration.State.afterPair
#print axioms MISR.Integration.Iteration.State.afterCount
#print axioms MISR.Integration.Iteration.State.afterCycle
#print axioms MISR.Integration.Iteration.State.afterPrimitive
#print axioms MISR.Integration.Destination.Native.Render.arrivalCost.domainCost
#print axioms MISR.Integration.Destination.Native.Render.arrivalCost.mono
#print axioms MISR.Integration.Destination.Native.Render.arrival_or
#print axioms MISR.Integration.Destination.Native.Render.arrival_union
#print axioms MISR.Integration.Destination.Native.Render.arrival_union_le
#print axioms MISR.Integration.Destination.Native.Render.part_arrival_of_local_rows
#print axioms MISR.Integration.Destination.Native.Render.part_cost_of_local_rows
#print axioms MISR.Integration.Destination.Native.Render.tile_arrival
#print axioms MISR.Integration.Destination.Native.Render.tile_cost
#print axioms MISR.Integration.Destination.Native.Render.clipped_arrival
#print axioms MISR.Integration.Destination.Native.Render.clipped_cost
#print axioms MISR.Integration.Destination.Native.Render.path_cost
#print axioms MISR.Integration.Destination.Native.Render.path_lift
#print axioms MISR.Integration.Destination.Native.Render.join_lift
#print axioms MISR.Integration.Destination.Native.Render.lift_path_system
#print axioms MISR.Integration.Destination.Native.Render.clipped_reverse
#print axioms MISR.Integration.Destination.Native.Render.clipped_away
#print axioms MISR.Integration.Destination.Native.Render.clipped_lift
#print axioms MISR.Integration.Destination.Native.Render.touch_unique
#print axioms MISR.Integration.Destination.Native.Render.path_off_loop
#print axioms MISR.Integration.Destination.Native.Render.Fragment.here
#print axioms MISR.Integration.Destination.Native.Render.offer_copy
#print axioms MISR.Integration.Destination.Native.Render.Pieces.here
#print axioms MISR.Integration.Destination.Native.Render.Pieces.inj
#print axioms MISR.Integration.Destination.Native.Render.Pieces.at_ring
#print axioms MISR.Integration.Destination.Native.Render.Pieces.installed
#print axioms MISR.Integration.Destination.Native.Render.Pieces.safe
#print axioms MISR.Integration.Destination.Native.Render.Pieces.rings
#print axioms MISR.Integration.Destination.Native.Render.Pieces.away
#print axioms MISR.Integration.Destination.Native.Render.Pieces.rev
#print axioms MISR.Integration.Destination.Native.Render.Pieces.lift
#print axioms MISR.Integration.Destination.Native.Render.Pieces.loops_le
#print axioms MISR.Integration.Destination.Native.Render.Pieces.count
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.on_row
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.keep
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.adjacency
#print axioms MISR.Integration.Destination.Native.Render.FreshPage.saved
#print axioms MISR.Integration.Iteration.normalized_iff
#print axioms MISR.Integration.Iteration.normalized
#print axioms MISR.Integration.Destination.Native.Render.fragment_at
#print axioms MISR.Integration.Destination.Native.Render.weave
#print axioms MISR.Integration.Iteration.update
#print axioms MISR.Integration.Iteration.oldStock
#print axioms MISR.Integration.Iteration.count_image
#print axioms MISR.Integration.Iteration.State.bridge
#print axioms MISR.Integration.Iteration.State.gained
#print axioms MISR.Integration.Iteration.State.hop
#print axioms MISR.Integration.Iteration.State.run
#print axioms MISR.Integration.Destination.Native.Render.overlay_charts
#print axioms MISR.Integration.Destination.Native.Render.overlay_tile
#print axioms MISR.Integration.Destination.Native.Render.Sewing.permissions_eq
#print axioms MISR.Integration.Destination.Native.Render.Sewing.ring_lift
#print axioms MISR.Integration.Destination.Native.Render.Sewing.path_sub
#print axioms MISR.Integration.Destination.Native.Render.Sewing.paired_of_sub
#print axioms MISR.Integration.Destination.Native.Render.Sewing.assemble
#print axioms MISR.Integration.Destination.Native.Render.Sewing.ofCost
#print axioms MISR.Integration.Destination.Native.Render.Sewing.numeric
#print axioms MISR.Integration.Destination.Native.Render.Sewing.price_le
#print axioms MISR.Integration.Destination.Native.Render.Sewing.absorb
#print axioms MISR.Integration.Destination.Native.Render.strip_arrival
#print axioms MISR.Integration.Destination.Native.Render.arrival_path
#print axioms MISR.Integration.Destination.Native.Render.panels_le_rows
#print axioms MISR.Integration.Destination.Native.Render.Sewing.Built.mem
#print axioms MISR.Integration.Destination.Native.Render.Sewing.Built.data
#print axioms MISR.Integration.Destination.Native.Render.Sewing.Built.cap
#print axioms MISR.Integration.Destination.Native.Render.Sewing.Built.onto
#print axioms MISR.Integration.Destination.Native.Render.Sewing.Built.kept
#print axioms MISR.Integration.Destination.Native.Render.Sewing.localLift
#print axioms MISR.Integration.Destination.Native.Render.Sewing.stage
#print axioms MISR.Integration.Destination.Native.Render.Sewing.ofArrival
#print axioms MISR.Integration.Destination.Native.Render.Sewing.tight
#print axioms MISR.Integration.Destination.Native.Render.Pieces.arrival
#print axioms MISR.Integration.Destination.Native.Render.Pieces.stage
#print axioms MISR.Integration.Iteration.finish
#print axioms MISR.Integration.Iteration.deferred_of_update
#print axioms MISR.Integration.Global.deferred
#print axioms MISR.Integration.Global.linear_dissection
#print axioms MISR.Integration.Global.real_dissection
#print axioms MISR.Statement.segment_dissection
#print axioms MISR.Integration.Global.quantitative
#print axioms MISR.Statement.explicit_width
-- END deferred proof checks

-- Weighted MISR, both machine input conventions
#print axioms MISR.Statement.weighted_misr
#print axioms MISR.Integration.Weighted.rectangle_width
#print axioms MISR.Integration.Weighted.header_room
#print axioms MISR.Integration.Weighted.absorb
#print axioms MISR.Integration.Weighted.segments
#print axioms MISR.Integration.Weighted.weaken
#print axioms MISR.Integration.Weighted.lift_width
#print axioms MISR.Integration.Weighted.representatives
#print axioms MISR.Integration.Weighted.grid_exact
#print axioms MISR.Integration.Weighted.grid
#print axioms MISR.Integration.Weighted.ranked
#print axioms MISR.Integration.Weighted.width_ge
#print axioms MISR.Integration.Weighted.width_large
#print axioms MISR.Integration.Weighted.clamp_width
#print axioms MISR.Integration.Weighted.poly_capped_width
#print axioms MISR.Integration.Weighted.machine
#print axioms MISR.Integration.Weighted.guarantee
#print axioms MISR.Integration.Weighted.ptas
#print axioms MISR.Integration.Weighted.rational_ptas
#print axioms MISR.Integration.Weighted.header_time
#print axioms Lax610153Proofs.weighted_segments
#print axioms Lax610153Proofs.fast_local_cuts
#print axioms Lax610153Proofs.disk_recursion
#print axioms Lax610153Proofs.capped_rectangle_guarantee_of_valid
#print axioms Lax610153Proofs.capped_table_time_of_ranked_proper
#print axioms Lax610153Proofs.stack_compile
#print axioms Lax610153Proofs.execute_sound
#print axioms Lax610153Proofs.execute_ok
#print axioms Lax610153Proofs.decode_answer
#print axioms Lax610153Proofs.total_padded
#print axioms Lax610153Proofs.move_header
