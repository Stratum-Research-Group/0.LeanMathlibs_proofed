import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.BoundaryTubeTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltPartnersOfGeometricCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BallRepresentatives
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift

universe u

namespace GeometricCenterFiber

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.v_constantCoeff_lt_one_of_mem_span_teichmuller {ξ x : WittVector p O} {c : O} (hξ : IsDistinguished Vp ξ) (hc : Vp.v c < 1)
    (hx : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))) :
    Vp.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  have hmap := Ideal.mem_map_of_mem (WittVector.constantCoeff (p := p) (R := O)) hx
  rw [Ideal.map_span] at hmap
  have hle : Ideal.span ((WittVector.constantCoeff (p := p) (R := O)) ''
      ({WittVector.teichmuller p c, WittVector.teichmuller p a + (p : WittVector p O) * w} :
        Set (WittVector p O))) ≤ ltOneIdeal Vp := by
    rw [Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl
    · show Vp.v (WittVector.constantCoeff (WittVector.teichmuller p c)) < 1
      rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]; exact hc
    · show Vp.v (WittVector.constantCoeff (WittVector.teichmuller p a + (p : WittVector p O) * w)) < 1
      rw [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
        WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
      exact ha
  exact hle hmap

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.valuation_constantCoeff_lt_one_of_untiltNorm_lt_one {ξ x : WittVector p O} (hξ : IsDistinguished Vp ξ) (hx : untiltNorm Vp ξ x < 1) :
    Vp.v (WittVector.constantCoeff x) < 1 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  have hne : ((fun c => Vp.v c) '' {c : O | x ∈ Ideal.span
      ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))}).Nonempty := by
    refine ⟨Vp.v 1, 1, ?_, rfl⟩
    show x ∈ Ideal.span _
    have h1 : (1 : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O)) := by
      rw [map_one]; exact Ideal.subset_span (Set.mem_insert _ _)
    rw [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]; exact Submodule.mem_top
  obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hx
  exact v_constantCoeff_lt_one_of_mem_span_teichmuller hξ hlt hc

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {mt : ℕ} {t : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.constantCoeff_teichmuller (c : O) : WittVector.constantCoeff (WittVector.teichmuller p c) = c := by
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.valuation_constantCoeff_sub_lt_one_of_corresponds {D : DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t} {j : D.S →+* WittVector p O} {τ : D.S →+* O}
    (hj : D.IsChartLift Vp P j) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j τ) (s : D.S) :
    Vp.v (WittVector.constantCoeff (j s) - τ s) < 1 := by
  obtain ⟨-, -, hd, -, -⟩ := hj
  have h := v_constantCoeff_lt_one_of_mem_span_teichmuller hd hc.1.2 (hc.2.2 s)
  rwa [map_sub, constantCoeff_teichmuller] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.valuation_constantCoeff_sub_lt_one_of_sameGeometricCenter {D : DoubleChart p Λ K kb Kb} {P₁ P₂ : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K}
    {j₁ j₂ : D.S →+* WittVector p O} (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P₁ P₂ R) (hDR : D.R ≤ R)
    (h₁ : D.IsChartLift Vp P₁ j₁) (h₂ : D.IsChartLift Vp P₂ j₂) (s₀ : D.S) :
    Vp.v (WittVector.constantCoeff (j₂ s₀ - j₁ s₀)) < 1 := by
  obtain ⟨x, y, hxy⟩ := (D.modπ 1).1 s₀
  have hπ : ∀ {P : UntiltPoint Vp Λ K t} {j : D.S →+* WittVector p O}, D.IsChartLift Vp P j →
      WittVector.constantCoeff (j (D.C.monomial ^ 1 * y)) ∈ ltOneIdeal Vp := fun {P j} hj => by
    rw [pow_one, map_mul, map_mul]
    refine Ideal.mul_mem_right _ _ (valuation_constantCoeff_lt_one_of_untiltNorm_lt_one hj.2.2.1 ?_)
    exact_mod_cast (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift Vp D P j hj).2.2
  suffices h : WittVector.constantCoeff (j₂ (s₀ - D.C.monomial ^ 1 * y) - j₁ (s₀ - D.C.monomial ^ 1 * y)) ∈ ltOneIdeal Vp by
    have h' := (ltOneIdeal Vp).sub_mem ((ltOneIdeal Vp).add_mem h (hπ h₂)) (hπ h₁)
    simp only [map_sub] at h' ⊢
    have h2 : Vp.v _ < 1 := h'
    convert h2 using 2
    ring
  generalize hs : s₀ - D.C.monomial ^ 1 * y = s
  have hx : D.ι x = Ideal.Quotient.mk _ s := by rw [← hs, map_sub, ← hxy, sub_sub_cancel]
  obtain ⟨hR₁, -, -, -, hη₁⟩ := h₁
  obtain ⟨hR₂, -, -, -, hη₂⟩ := h₂
  have e₁ := hη₁ x s hx.symm
  have e₂ := hη₂ x s hx.symm
  have h := hS.2.2 (x : K) (hR₁ x) (hR₂ x) (hDR x.2) (j₁ s) e₁.symm
  rw [e₂, ← map_sub, ← map_sub, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.untiltFieldNorm_algebraMap_mk (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P₂.dist] at h
  exact valuation_constantCoeff_lt_one_of_untiltNorm_lt_one P₂.dist h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.valuation_chartForm_sub_lt_one_of_sameGeometricCenter {D : DoubleChart p Λ K kb Kb} {P₁ P₂ : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K}
    {j₁ j₂ : D.S →+* WittVector p O} {τ₁ τ₂ : D.S →+* O} (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P₁ P₂ R) (hDR : D.R ≤ R)
    (h₁ : D.IsChartLift Vp P₁ j₁) (h₂ : D.IsChartLift Vp P₂ j₂)
    (hc₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j₁ τ₁) (hc₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j₂ τ₂) (s : D.S) : Vp.v (τ₁ s - τ₂ s) < 1 := by
  have a := valuation_constantCoeff_sub_lt_one_of_corresponds h₁ hc₁ s
  have b := valuation_constantCoeff_sub_lt_one_of_corresponds h₂ hc₂ s
  have c := valuation_constantCoeff_sub_lt_one_of_sameGeometricCenter hS hDR h₁ h₂ s
  rw [map_sub] at c
  have e : τ₁ s - τ₂ s = ((WittVector.constantCoeff (j₂ s) - τ₂ s) -
      (WittVector.constantCoeff (j₂ s) - WittVector.constantCoeff (j₁ s))) -
      (WittVector.constantCoeff (j₁ s) - τ₁ s) := by ring
  rw [e]
  exact (ltOneIdeal Vp).sub_mem ((ltOneIdeal Vp).sub_mem b c) a

end

end GeometricCenterFiber

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
