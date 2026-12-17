import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CoordinateCorrespondenceExistence.CoordinateCorrespondenceExistence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop :=
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb)
    (S' : Type u) [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : K) (Del : S') (μ : Fin D.n → ℕ),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.IsJacobianChartSetting V F Fb red D T Tb P τP R Rb C' L Lb A' σ' z δ f₀ Del μ →
    ∀ [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime]
      (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.IsCompatibleFractionFieldEmbedding D C' L z ιK →
    ∀ (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R' : Subalgebra Λ K), D.Corresponds V Q τQ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (T : Set K))) Q R' → R ≤ R' →
      ∃ (j' : S' →+* WittVector p O) (τ₀' : Fin D.n → O) (sQ σQ : S' →+* O) (τ : D.S →+* O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ₀' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) ∧ D.IsChartLiftOf V Q (j'.comp L.Φ) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C' j' sQ ∧
        D.IsChartTiltOf V τQ τ ∧ σQ.comp Lb.Φ = τ ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V sQ σQ ∧
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') sQ σQ : ℝ) * V.v (sQ Del) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' sQ) ∧
        ∀ (x : Kb) (hx : x ∈ τQ.R), x ∈ Rb → ∀ s m : S', m ∉ z →
          ιK x * algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z m) =
            algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s) →
          τQ.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (σQ m) = algebraMap O (FractionRing O) (σQ s)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsPartnerLifts
