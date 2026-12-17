import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ClosedFibers
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BoundedTaylorDecomposition
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BaseChangeInverse
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AutomorphismExistence
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientAutomorphism
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AdmissibleQuotient
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Flatness
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.InvariantDescent
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TowerExistence
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiniteFiberConstants
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiniteEndomorphismFiber
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UnipotentGroup
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HullGeneration
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BoundedEndomorphisms
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.InvertibleBoundedSubstitution
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SemistableReductionOfStable
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.LinearCompactness
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves
variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem hasBasis_nhds : hullNeighborhood k := taylorDecomposition_bounded (p := p)

theorem invariant_baseChange : invariantBaseChange.{u} p := exists_inverse_baseChange (isClosed_tower p)

theorem exists_section : sigmaExtension k p := exists_automorphism (isClosed_tower p)

theorem quotient_locus : quotientPropertyDatum k p := quotient_map_isAutomorphism (isClosed_tower p) (invariant_baseChange p) (exists_section k p)

theorem quotient_tower (hC : cyclicLayer.{u} p) : quotientTower k p := admissibleQuotient_exists (isClosed_tower p) hC (constant_displacement_of_isClosed k p)

theorem flat_tower (hC : cyclicLayer.{u} p) (hB : GlobalFrames.BreaksDeckGroup k p) (hF : fiberExtension k p) : flatTensor k p :=
  flatness hB (quotient_tower k p hC) (quotient_locus k p) hF (isClosed_tower p) (exists_large_extension k p)

theorem flat_of_isClosed (hC : cyclicLayer.{u} p) (hB : GlobalFrames.BreaksDeckGroup k p) (hF : fiberExtension k p) (hS : standardPropertyDatum k p) :
    AffineSemistableModels.IsFlatChart k p := isFlat_baseChange (flat_tower k p hC hB hF) hS GlobalFrames.exists_generator (isClosed_tower p)

theorem isUnipotent_of_dvr (hU : DimensionThree.UnipotentCurve.{u} p) : unipotentDatum.{u} p := exists_triangular_basis_of_unipotent (exists_central_additiveGroup hU)

theorem hull_eq (hA : HullAttracting k) (hD : HullDense k) (hU : DimensionThree.UnipotentCurve.{u} p) (hS : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.stabilizer.{u} p) : ExistsHull k :=
  Desingularization.SemistableReduction.RegularModels.HullDynamics.hull_eq hA hD (hullGeneratesAlgebra_of_hullAttracting hA (isUnipotent_of_dvr p hU))
    (isBounded_endomorphism (semistableReduction_of_stable hS) polynomial_root_approximation GlobalFrames.exists_generator) (fiber_volume_eq k p)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
