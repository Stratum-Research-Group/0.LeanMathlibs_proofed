import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.NormPositivity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TubeIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TubeIdealNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.PrincipalChartCenters
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.CentersCompareOnPrincipalCharts (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R ⊆ F.X → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb ⊆ Fb.X → Function.Surjective red → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D →
    (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)}) →
    (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πRb : D.Rb) : Kb)}) →
    D.IsMatchedWithPolyCondition V T Tb →
    ∀ (P₁ P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τ₁ τ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R₁ R₂ : Subalgebra Λ K) (Rb₁ Rb₂ : Subalgebra kb Kb),
      D.Corresponds V P₁ τ₁ → D.Corresponds V P₂ τ₂ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K))) P₁ R₁ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (T : Set K))) P₂ R₂ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Tb : Set Kb))) τ₁ Rb₁ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Tb : Set Kb))) τ₂ Rb₂ →
      ((∀ (d : ℕ) (h : K), h ∈ D.R →
          h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K) →
          P₁.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P₁ T ^ d → P₂.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P₂ T ^ d) ↔
       (∀ (d : ℕ) (h : Kb), h ∈ D.Rb →
          h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb) →
          τ₁.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τ₁ Tb ^ d → τ₂.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τ₂ Tb ^ d))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.tubes_of_centersCompareOnPrincipalCharts (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V)
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hNb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hRees : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion Λ)
    (hB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hG' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties kb) (hV' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb) (hRees' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion kb)
    (hPP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.CentersCompareOnPrincipalCharts V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb := by
  intro hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb hch hsub hchb hsubb hred hRC hπ hπb hMP P₁ P₂ τ₁ τ₂ R₁ R₂ Rb₁ Rb₂
    hC₁ hC₂ hU₁ hU₂ hT₁ hT₂
  have hPP' := hPP hAC K Kb jj F Fb red D T Tb hch hsub hchb hsubb hred hRC hπ hπb hMP P₁ P₂ τ₁ τ₂ R₁ R₂ Rb₁ Rb₂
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
  have hp₁ : w₁.v ((D.πR : D.R) : K) ≠ 0 := by rw [e₁]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.untiltNorm_pos V hN D P₁ τ₁ hC₁
  have hp₂ : w₂.v ((D.πR : D.R) : K) ≠ 0 := by rw [e₂]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.untiltNorm_pos V hN D P₂ τ₂ hC₂
  have hq₁ : u₁.v ((D.πRb : D.Rb) : Kb) ≠ 0 := by rw [f₁]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.tiltNorm_pos V D P₁ τ₁ hC₁
  have hq₂ : u₂.v ((D.πRb : D.Rb) : Kb) ≠ 0 := by rw [f₂]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.tiltNorm_pos V D P₂ τ₂ hC₂
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.le_iff_forall_lt_biSup_pow_of_mem_normalizedBlowup hB hG hV hNb hP hRees F D.R ((D.πR : D.R) : K) T hch hsub hπ D.πR.2 hT hne hm
      w₁ w₂ R₁ R₂ hR₁ c₁ hR₂ c₂ hp₁ hp₂,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.le_iff_forall_lt_biSup_pow_of_mem_normalizedBlowup hB' hG' hV' hNb' hP' hRees' Fb D.Rb ((D.πRb : D.Rb) : Kb) Tb hchb hsubb hπb D.πRb.2 hTb hneb hmb
      u₁ u₂ Rb₁ Rb₂ hRb₁ d₁ hRb₂ d₂ hq₁ hq₂, e₁, e₂, f₁, f₂]
  exact hPP'

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.PrincipalChartCenters
