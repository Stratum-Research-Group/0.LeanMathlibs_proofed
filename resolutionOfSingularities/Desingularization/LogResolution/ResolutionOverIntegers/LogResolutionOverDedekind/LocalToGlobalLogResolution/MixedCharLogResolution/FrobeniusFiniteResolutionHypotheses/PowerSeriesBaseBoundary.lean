import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrobeniusFiniteResolutionHypotheses.FrobeniusFiniteConsequences
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalFamily
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FrobeniusFiniteReduction
open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic
universe u

variable (B : CohenPowerSeriesBase.{u})

instance instFrobeniusFiniteResidueField : Desingularization.LogResolution.FrobeniusFinite B.κ := (Desingularization.LogResolution.FrobeniusFinite.iff_finite_frobenius B.κ B.p).2 B.ffin

def toBoundaryVarietyOverPowerSeriesBase {K : Type u} [Field K] [Algebra (PowerSeriesBaseRing B) K] (F : EquivariantBoundaryVariety (PowerSeriesBaseRing B) K 0) (hp : F.p = B.p) (sc1 : BoundaryContainsParameters F B.parameters)
    (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) : InvertibleBoundaryVariety (PowerSeriesBaseRing B) K 0 B.p B.parameters :=
  { toEquivariantBoundaryVariety := F, pe := hp, algebraMap_mem_boundaryIdeal := sc1, pinv := hπ }

@[simp] theorem toBoundaryVarietyOverPowerSeriesBase_toEquivariantBoundaryVariety {K : Type u} [Field K] [Algebra (PowerSeriesBaseRing B) K] (F : EquivariantBoundaryVariety (PowerSeriesBaseRing B) K 0) (hp : F.p = B.p)
    (sc1 : BoundaryContainsParameters F B.parameters) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) : (toBoundaryVarietyOverPowerSeriesBase B F hp sc1 hπ).toEquivariantBoundaryVariety = F := rfl

theorem logPrincipalization_of_boundaryContainsParameters : ∀ (K : Type u) [Field K] [Algebra (PowerSeriesBaseRing B) K] [FaithfulSMul (PowerSeriesBaseRing B) K] (F : EquivariantBoundaryVariety (PowerSeriesBaseRing B) K 0),
    F.p = B.p → BoundaryContainsParameters F B.parameters → IsQuasiProjective F.X → (∀ R ∈ F.X, IsPrincipalAt F.π R) →
    ∀ (l : ℕ) (I : Fin l → IdealSheaf (PowerSeriesBaseRing B) K), IdealsCosupportedInBoundary F I → LogPrincipalization F I := by
  intro K _ _ _ F hp sc1 hQP hπ l I hI
  exact quasiProjectiveLogPrincipalization_of_frobeniusFinite B.p B.κ (PowerSeriesBaseRing B) B.red B.s B.parameters B.φ B.hB K (toBoundaryVarietyOverPowerSeriesBase B F hp sc1 hπ) hQP l I hI

theorem normSphereGermAxioms_of_boundaryContainsParameters {K : Type u} [Field K] [Algebra (PowerSeriesBaseRing B) K] [FaithfulSMul (PowerSeriesBaseRing B) K] (F : EquivariantBoundaryVariety (PowerSeriesBaseRing B) K 0)
    (hp : F.p = B.p) (sc1 : BoundaryContainsParameters F B.parameters) (hQP : IsQuasiProjective F.X) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) : NormSphereGermAxioms F :=
  (germAxioms_and_normSphereGermProperties_of_frobeniusLiftBase B.p B.κ (PowerSeriesBaseRing B) B.red B.s B.parameters B.φ B.hB).1 B.hB K (toBoundaryVarietyOverPowerSeriesBase B F hp sc1 hπ) hQP hπ

theorem normSphereGerm_canGlue_and_canJoin_of_boundaryContainsParameters {K : Type u} [Field K] [Algebra (PowerSeriesBaseRing B) K] [FaithfulSMul (PowerSeriesBaseRing B) K] (F : EquivariantBoundaryVariety (PowerSeriesBaseRing B) K 0)
    (hp : F.p = B.p) (sc1 : BoundaryContainsParameters F B.parameters) (hQP : IsQuasiProjective F.X) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) (h : NormSphereGermAxioms F)
    (hP : ValuativePointProperties (PowerSeriesBaseRing B)) (hM : ModelProperties (PowerSeriesBaseRing B)) : (germOfNormSphere F h hP hM).CanGlue ∧ (germOfNormSphere F h hP hM).CanJoin 0 0 := by
  obtain ⟨-, hG, hF, hJ⟩ := germAxioms_and_normSphereGermProperties_of_frobeniusLiftBase B.p B.κ (PowerSeriesBaseRing B) B.red B.s B.parameters B.φ B.hB
  have hX : CohenRingPBasis.LogPrincipalizationOfFrames.IsQuasiProjectivePrincipalBoundary (PowerSeriesBaseRing B) B.p B.parameters (toBoundaryVarietyOverPowerSeriesBase B F hp sc1 hπ) := ⟨hQP, hπ⟩
  have hGl := hG B.hB K (toBoundaryVarietyOverPowerSeriesBase B F hp sc1 hπ) h hP hM hX
  have hPF := hF B.hB K (toBoundaryVarietyOverPowerSeriesBase B F hp sc1 hπ) h hP hM hX
  have hJD := hJ B.hB K (toBoundaryVarietyOverPowerSeriesBase B F hp sc1 hπ) h hP hM hX
  exact ⟨hGl, TorsorLogResolution.join_zero_zero_of_joinDom hGl hPF hJD⟩

theorem existsSncBlowupsCenteringDominatedPoints_powerSeriesBaseRing : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints (PowerSeriesBaseRing B) B.parameters :=
  (gaussPointStabilityAndGluingProperties_of_frobeniusLiftBase B.p B.κ (PowerSeriesBaseRing B) B.red B.s B.parameters B.φ B.hB).2.2.1

theorem toricResolutionOfPrincipalBoundary_powerSeriesBaseRing : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfPrincipalBoundary (PowerSeriesBaseRing B) B.parameters :=
  (toricClosingProperties_of_frobeniusLiftBase B.p B.κ (PowerSeriesBaseRing B) B.red B.s B.parameters B.φ B.hB).exists_monomial_admissibleIdeal

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FrobeniusFiniteReduction
