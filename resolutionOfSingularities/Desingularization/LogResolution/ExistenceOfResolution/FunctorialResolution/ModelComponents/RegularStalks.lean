import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BlowupAndPullbackDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IrreducibleComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationOverLocalizedIntegers.NormalizationOverLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FlatSeparatedModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupLocalizedIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveSpaceCoordinateRatios
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeLogPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VanishingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.RegularStalks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isRegularLocalRing_stalk_opens {Y : Scheme.{u}} (h : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) (U : Y.Opens) (x : U) :
    IsRegularLocalRing (U.toScheme.presheaf.stalk x) := by
  haveI := h (U.ι x)
  exact IsRegularLocalRing.of_ringEquiv (U.stalkIso x).symm.commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegrallyClosed_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] : IsIntegrallyClosed R := by
  obtain ⟨_, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.regularLocalRingsAreFactorial.{u} R
  haveI := hu
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.natCast_mem_modelIdeal {k Kf : Type u} [CommRing k] [Field Kf] [Algebra k Kf] {S : Scheme.{u}} [IsIntegral S]
    (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k Kf) (I : S.IdealSheafData) (n : ℕ) (hI : ∀ U : S.affineOpens, ((n : ℕ) : Γ(S, U)) ∈ I.ideal U)
    (x : S) : (n : Kf) ∈ M.idealOfSheaf I (M.point x) := by
  obtain ⟨U, hU, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.exists_isAffineOpen_mem x
  refine ⟨x, rfl, Submodule.subset_span ?_⟩
  refine Set.mem_iUnion.2 ⟨⟨U, hU⟩, Set.mem_iUnion.2 ⟨hx, ⟨(n : Γ(S, U)), hI ⟨U, hU⟩, ?_⟩⟩⟩
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.RegularStalks
