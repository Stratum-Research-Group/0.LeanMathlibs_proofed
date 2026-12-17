import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormalizedBlowupSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UniformizerSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.PrincipalBoundaryCenterComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.ReesConditionIffTiltReesCondition (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → spec D.R ⊆ F.X → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → spec D.Rb ⊆ Fb.X → Function.Surjective red → IsReductionCompatible V red D →
    (∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)}) →
    (∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.πRb : D.Rb) : Kb)}) →
    D.IsMatchedWithPolyCondition V t T Tb →
    ∀ (P₁ P₂ : UntiltPoint V Λ K t) (τ₁ τ₂ : TiltPoint V kb Kb) (R₁ R₂ : Subalgebra Λ K) (Rb₁ Rb₂ : Subalgebra kb Kb),
      D.Corresponds V P₁ τ₁ → D.Corresponds V P₂ τ₂ →
      IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) (fun R => spanIn R (T : Set K))) P₁ R₁ →
      IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) (fun R => spanIn R (T : Set K))) P₂ R₂ →
      IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) (fun R => spanIn R (Tb : Set Kb))) τ₁ Rb₁ →
      IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) (fun R => spanIn R (Tb : Set Kb))) τ₂ Rb₂ →
      ((∀ (d : ℕ) (h : K), h ∈ D.R →
          h ∈ idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K) →
          P₁.seminorm h < untiltMaxNorm P₁ T ^ d → P₂.seminorm h < untiltMaxNorm P₂ T ^ d) ↔
       (∀ (d : ℕ) (h : Kb), h ∈ D.Rb →
          h ∈ idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb) →
          τ₁.seminorm h < tiltMaxNorm τ₁ Tb ^ d → τ₂.seminorm h < tiltMaxNorm τ₂ Tb ^ d))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.centerLeIffTiltCenterLe_of_reesCondition (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hN : UntiltNormIsValuation V)
    (hB : ChartAxioms Λ) (hG : GradingProperties Λ) (hV : VarietyProperties Λ) (hNb : NormalizedBlowupProperties Λ) (hP : ValuativePointProperties Λ) (hRees : ReesSpecializationCriterion Λ)
    (hB' : ChartAxioms kb) (hG' : GradingProperties kb) (hV' : VarietyProperties kb) (hNb' : NormalizedBlowupProperties kb) (hP' : ValuativePointProperties kb) (hRees' : ReesSpecializationCriterion kb)
    (hReesConditionIffTilt : ReesConditionIffTiltReesCondition V Λ kb hBd) : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb hBd := by
  intro hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb hch hsub hchb hsubb hred hRC hπ hπb hMP P₁ P₂ τ₁ τ₂ R₁ R₂ Rb₁ Rb₂
    hC₁ hC₂ hU₁ hU₂ hT₁ hT₂
  have hPP' := hReesConditionIffTilt hAC K Kb jj F Fb red D T Tb hch hsub hchb hsubb hred hRC hπ hπb hMP P₁ P₂ τ₁ τ₂ R₁ R₂ Rb₁ Rb₂
    hC₁ hC₂ hU₁ hU₂ hT₁ hT₂
  obtain ⟨hT, hTb, hne, hneb, hm, hmb, -, -⟩ := hMP
  obtain ⟨hR₁, w₁, hO₁, c₁⟩ := hU₁
  obtain ⟨hR₂, w₂, hO₂, c₂⟩ := hU₂
  obtain ⟨hRb₁, u₁, hQ₁, d₁⟩ := hT₁
  obtain ⟨hRb₂, u₂, hQ₂, d₂⟩ := hT₂
  have e₁ : w₁.v = P₁.seminorm := funext hO₁.2
  have e₂ : w₂.v = P₂.seminorm := funext hO₂.2
  have f₁ : u₁.v = τ₁.seminorm := funext hQ₁.2
  have f₂ : u₂.v = τ₂.seminorm := funext hQ₂.2
  have hp₁ : w₁.v ((D.πR : D.R) : K) ≠ 0 := by rw [e₁]; exact seminorm_uniformizer_ne_zero V hN D P₁ τ₁ hC₁
  have hp₂ : w₂.v ((D.πR : D.R) : K) ≠ 0 := by rw [e₂]; exact seminorm_uniformizer_ne_zero V hN D P₂ τ₂ hC₂
  have hq₁ : u₁.v ((D.πRb : D.Rb) : Kb) ≠ 0 := by rw [f₁]; exact seminorm_tiltUniformizer_ne_zero V D P₁ τ₁ hC₁
  have hq₂ : u₂.v ((D.πRb : D.Rb) : Kb) ≠ 0 := by rw [f₂]; exact seminorm_tiltUniformizer_ne_zero V D P₂ τ₂ hC₂
  rw [le_iff_forall_seminorm_lt_of_mem_normalizedBlowup hB hG hV hNb hP hRees F D.R ((D.πR : D.R) : K) T hch hsub hπ D.πR.2 hT hne hm
      w₁ w₂ R₁ R₂ hR₁ c₁ hR₂ c₂ hp₁ hp₂,
    le_iff_forall_seminorm_lt_of_mem_normalizedBlowup hB' hG' hV' hNb' hP' hRees' Fb D.Rb ((D.πRb : D.Rb) : Kb) Tb hchb hsubb hπb D.πRb.2 hTb hneb hmb
      u₁ u₂ Rb₁ Rb₂ hRb₁ d₁ hRb₂ d₂ hq₁ hq₂, e₁, e₂, f₁, f₂]
  exact hPP'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart
