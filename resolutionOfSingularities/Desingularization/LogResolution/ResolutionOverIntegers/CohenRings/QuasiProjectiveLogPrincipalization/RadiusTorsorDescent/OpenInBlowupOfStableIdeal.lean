import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianBoundInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.UntiltCenterComparison

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization


open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters B.F tt)]

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint  in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.isOpenInBlowupOfStableIdeal_of_chartAxioms (hB : ChartAxioms k) (hV : VarietyProperties k) (hM : ModelProperties k) (i : ℕ) [FaithfulSMul k (T.Kf (i+1))] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.IsOpenInBlowupOfStableIdeal V tt T i := by
  intro s' Vt V' hVt hs' hV'o _ hOv
  obtain ⟨⟨Wt, hWt, hVtW⟩, -⟩ := hVt
  have hQ : (T.X' (i+1)).F.IsAdmissibleIdeal (T.X' (i+1)).F.X s' := ⟨hs'.1, hs'.2.1, hs'.2.2.1⟩
  have hidl : IsCoherentIdeal Vt (pullback (T.X' (i+1)).F.X s') :=
    (hM.pullbackIdealQuasiCoherent (T.Kf (i+1)) (i+1) (T.X' (i+1)).F Wt Vt s' hWt hVtW hQ).1
  refine ⟨hidl, fun R hR => ?_, hV'o.2⟩
  have hRn := hV'o.1 hR
  obtain ⟨R₀, hR₀, j, hj, hj0, A, hA, hRA, hdom⟩ := id hRn
  obtain ⟨Rt, hRt, hdomt⟩ := hOv R hR
  obtain ⟨Jt, -, rfl⟩ := hWt
  have hRtn := hVtW.1 hRt
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hdom1⟩ := id hRtn
  have hLocR : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint.isLocalSubalgebra_of_mem_normalizedBlowup hB hRn
  have hLocRt : IsLocalSubalgebra Rt := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint.isLocalSubalgebra_of_mem_normalizedBlowup hB hRtn
  have hvar := (T.X' (i+1)).F.var
  have h10 : R₁ = R₀ :=
    hV.dom_eq hvar hR₁ hR₀ hLocR (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint.dominates_trans hdomt hdom1) hdom
  subst h10
  have hunder : ∀ R' ∈ (T.X' (i+1)).F.X, Dominates Rt R' → R' = R₁ := fun R' hR' hd =>
    hV.dom_eq hvar hR' hR₁ hLocRt hd hdom1
  have hsub : s' R₁ ⊆ pullback (T.X' (i+1)).F.X s' Rt := fun g hg =>
    Submodule.subset_span ⟨R₁, hR₁, hdom1, hg⟩
  have hAR : A ≤ R := NormalizedBlowupProperties.le_of_mem_spec hRA
  have hdivA : ∀ g ∈ s' R₁, g / j ∈ R := fun g hg => by
    apply hAR; rw [hA]; apply NormalizedBlowupProperties.le_normalization
    exact Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)
  refine ⟨Rt, hRt, j, hsub hj, hj0, _, rfl, ?_, hdomt⟩
  refine hB.mid hRA ?_ ?_
  · rw [hA]
    apply NormalizedBlowupProperties.normalization_mono hB
    apply Algebra.adjoin_mono
    exact Set.union_subset_union hdom1.1 (Set.image_mono hsub)
  · apply NormalizedBlowupProperties.normalization_le hB _ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint.isNormal_of_mem_normalizedBlowup hB hRn)
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hdomt.1 hx
    · refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.GaussPoint.div_mem_of_mem_spanIn hdomt.1 ?_ hf
      rintro g ⟨R', hR', hd, hg⟩
      rw [hunder R' hR' hd] at hg
      exact hdivA g hg

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
