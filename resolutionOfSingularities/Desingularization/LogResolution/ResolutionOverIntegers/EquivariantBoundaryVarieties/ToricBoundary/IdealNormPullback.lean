import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussNormBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBoundedProduct
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalMonomialGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FinsetMonomialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenLocusAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSpherePointOfLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PullToExtensionIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm Set
open scoped Pointwise
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem idealNorm_le_of_forall_pullback_le (hP : ValuativePointProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (a : IdealSheaf k K) (w : LocalSeminorm k K) {R : Subalgebra k K}
    (hc : w.IsCentredAt R) {R1 : Subalgebra k K} (hR1 : R1 ∈ F.X) (hd : Dominates R R1) {c : ℝ} (hc0 : 0 ≤ c)
    (hb : ∀ f ∈ pullback F.X a R, w.v f ≤ c) : idealNorm F.X a w ≤ c := by
  refine Real.sSup_le (fun t ht => ?_) hc0
  obtain ⟨R0, hR0, hc0', f, hf, rfl⟩ := ht
  obtain rfl := hP.cen_uniq F.var hR0 hR1 hc0' (EmptyNormSphere.isCentredAt_of_dominates hc hd)
  exact hb f (mem_pullback_of_dominates hR0 hd hf)

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility
