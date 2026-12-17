import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FiberResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupIdealUnitMembership
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizedClosurePredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FiberResidueMap end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FiberResidueMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace dxmodel
end dxmodel

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FiberResidueMap Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FiberResidueMap Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.divisorTowerLevelIsOpenInModel_of_modelProperties (hM : ModelProperties Λ) (hN : NormalizedBlowupProperties Λ) (hNV : NormalizedBlowupIsVariety Λ)
    (hNCO : NormalizedClosureCoveredByCharts Λ p κ red s t φ) (hOpenNormalizedClosureOfImage : IsOpenNormalizedClosureOfImage Λ p κ red s t φ) (hST : NormalizedStrictTransformEqBlowup Λ p κ red s t φ) (hTM : RadiusTorsorInBlowupModel Λ p κ red s t φ)
    (hTC : NormalizedClosureInRadiusTorsor Λ p κ red s t φ) (hPJ : PullbackFormIdealIsAdmissible Λ p κ red s t φ) : DivisorTowerLevelIsOpenInModel Λ p κ red s t φ := by
  intro hMB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hMB; haveI := hMB.isDomain; haveI := hMB.isNoetherianRing_of_frobeniusLiftBase; haveI := hMB.charZero
  intro D P
  have hNV' := hNV D.Hp.K (D.j + 1) D.Hp.F D.Hp.F.X D.JJ D.Hp.F.var D.Hp.F.inv D.q.1 D.q.2.1
  have hξVL : P.ξ ∈ D.blowupSpace := hNV'.2.2.2.1 P.ξ P.ξmem (one_mem_blowupIdeal P)
  have hS := hST hMB D.Hp.K (D.XT.KT (D.j + 1)) D.Hp.F.X D.JJ P.ξ P.fiberResidueMap D.Hp.F.var D.q.1 P.ξmem (one_mem_radicalIn_blowupIdeal P)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.fiberResidueMap_surjective P) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.fiberResidueMap_eq_zero_iff P)
  have hC := hOpenNormalizedClosureOfImage hMB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.finiteNormalization_of_frobeniusLiftBase hMB) D.Hp.K P.K' (D.XT.KT (D.j + 1)) D.blowupSpace P.η P.ξ P.ξη P.ρ P.ρX P.divisorSpace hNV'.1 hξVL P.ηmem
    P.surj P.ker P.ρXsurj P.ρXker (fun R' ⟨R, hR, hle, heq, _⟩ => ⟨R, hR, hle, heq⟩)
  obtain ⟨W, ⟨J, hJq, rfl⟩, hVo⟩ := D.xm.model
  obtain ⟨hInvV, hsub, hInvN, hne⟩ := hTC hMB D P
  have hr0 : 0 < D.S.radiusExponent := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega
  obtain ⟨hQ2, hsub2, -⟩ := hTM hMB (D.XT.KT D.j) (D.XT.KT (D.j + 1)) D.j (D.XT.FX D.j) (D.XT.FX (D.j + 1)) D.S.radiusExponent
    (D.XT.T D.j) J _ (D.XT.isRadiusTorsorFrame D.j) (D.XT.hyp D.j) hr0 hJq hVo hInvV
  have hN2 : IsOpenSubspace (normalizedClosure D.Hp.F.X P.ξ P.fiberResidueMap) (normalizedBlowup (D.XT.FX (D.j + 1)).X (pullToExtension (D.XT.FX D.j).X J)) :=
    Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FiberResidueMap.isOpenSubspace_of_subset (hNCO hMB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.finiteNormalization_of_frobeniusLiftBase hMB) D.Hp.K (D.XT.KT (D.j + 1)) D.Hp.F.X P.ξ P.fiberResidueMap D.Hp.F.var P.ξmem (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.fiberResidueMap_surjective P)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.fiberResidueMap_eq_zero_iff P)) (hsub.trans hsub2)
  have hW2 : (D.XT.FX (D.j + 1)).IsBlowupModel (normalizedBlowup (D.XT.FX (D.j + 1)).X (pullToExtension (D.XT.FX D.j).X J)) := ⟨_, hQ2, rfl⟩
  have hcl := hM.closeUp (D.XT.KT (D.j + 1)) (D.j + 1) (D.XT.FX (D.j + 1)) _ _ _ hW2 hN2 hne hInvN (hPJ hMB D P)
  have hW3 := hM.isModel_blowup hW2 hcl.1
  have hres := hN.res (hM.var hW2).1 hcl.1.1 hN2
  have hcong := hN.congr hcl.2
  refine ⟨_, hW3, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FiberResidueMap.isOpenSubspace_of_subset hC ?_⟩
  rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FiberResidueMap.fiberResidueMap_eq_compositeResidueMap, show D.blowupSpace = normalizedBlowup D.Hp.F.X D.JJ from rfl, hS, ← hcong]
  exact hres.2.1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
