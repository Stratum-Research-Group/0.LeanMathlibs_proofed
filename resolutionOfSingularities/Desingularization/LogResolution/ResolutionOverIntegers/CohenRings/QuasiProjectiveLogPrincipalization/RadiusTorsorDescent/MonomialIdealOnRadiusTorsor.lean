import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.NormalizedBlowupOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OrderFunction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.MonomialPullToTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {mm : ℕ} {tt : Fin mm → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RadiusTorsorBlowup.isMonomialIdealAt_pullToExtension_radiusTorsor (hb : ChartAxioms Λ) (hk : KrullDomainProperty Λ) (hv : VarietyProperties Λ) [FaithfulSMul Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
    (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) {W U : PointSpace Λ K} {r : ℕ} (hHU : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W U (frameBoundaryIdeal F) unitIdeal r)
    (hUvar : IsNormalVariety U) {T : K₂} (hRad : IsRadiusTorsorVariable F F₂ T r) {mc : IdealSheaf Λ K}
    (hmono : ∀ R ∈ U, IsMonomialIdealAt (frameBoundaryIdeal F) mc R) :
    ∀ R' ∈ radiusTorsor F U r T, IsMonomialIdealAt (frameBoundaryIdeal F₂) (pullToExtension U mc) R' := by
  have : FaithfulSMul Λ K₂ := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := Λ) (K := K)
  obtain ⟨hT, hTK, -, hπ₂, -⟩ := hRad
  intro R' hR'
  obtain ⟨A₁, p₁, p₂, hD₁, hR₁s⟩ := hR'
  have hRA := radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := Λ) hb hk K j F W U (frameBoundaryIdeal F) unitIdeal r hHU K₂ T hT hTK R'
    ⟨A₁, p₁, p₂, hD₁, hR₁s⟩ A₁ p₁ p₂ hD₁ hR₁s
  have hRU := hD₁.2.2.1 hRA
  have hloc : IsLocalSubalgebra (comapBase (K := K) R') := (hb.spec_iff.1 hRA).1
  have hJ : pullToExtension U mc R' = spanIn R' (algebraMap K K₂ '' (mc (comapBase (K := K) R') ∩
      boundaryMonoid (frameBoundaryIdeal F) (comapBase (K := K) R'))) :=
    ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hRU (RadiusTorsor.dominates_refl _)
      (fun R₃ hR₃ hd₃ => hv.dom_eq hUvar hR₃ hRU hloc hd₃ (RadiusTorsor.dominates_refl _)) (by exact hmono _ hRU)
  have key : ∀ m ∈ boundaryMonoid (frameBoundaryIdeal F) (comapBase (K := K) R'), algebraMap K K₂ m ∈ boundaryMonoid (frameBoundaryIdeal F₂) R' := by
    rintro m ⟨hmR, hm0, hrad⟩
    have hmR' : algebraMap K K₂ m ∈ R' := hmR
    refine ⟨hmR', (map_ne_zero _).2 hm0, ?_⟩
    apply ToricResolution.OrderLattice.spanIn_subset_radicalIn hmR'
    rintro f ⟨R₂, hR₂, hd₂, hf⟩
    rw [hπ₂ R₂ hR₂] at hf
    refine ToricResolution.OrderLattice.spanIn_subset_radicalIn hmR' ?_ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.spanIn_mono hd₂.1 hf)
    rintro _ ⟨g, ⟨R, hR, hdR, hg⟩, rfl⟩
    have hdom : Dominates (comapBase (K := K) R') R :=
      RadiusTorsor.dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.dominates_comapBase hd₂) hdR
    obtain ⟨hgR, n, hn⟩ := hrad (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.pullback_subset_of_dominates hdom hg)
    exact ⟨hgR, n, by rw [← map_pow]; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.algebraMap_mem_spanIn_singleton hn⟩
  show pullToExtension U mc R' = spanIn R' (pullToExtension U mc R' ∩ boundaryMonoid (frameBoundaryIdeal F₂) R')
  rw [hJ]
  apply Set.Subset.antisymm
  · intro x hx
    refine Submodule.span_mono (fun y hy => ?_) hx
    obtain ⟨m, ⟨hm, hmM⟩, rfl⟩ := hy
    exact ⟨Submodule.subset_span ⟨m, ⟨hm, hmM⟩, rfl⟩, key m hmM⟩
  · intro x hx
    have h1 := Submodule.span_mono (R := R') Set.inter_subset_left hx
    have h2 : x ∈ spanIn R' (spanIn R' (algebraMap K K₂ '' (mc (comapBase (K := K) R') ∩
        boundaryMonoid (frameBoundaryIdeal F) (comapBase (K := K) R')))) := h1
    rwa [ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le le_rfl] at h2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RadiusTorsorBlowup
