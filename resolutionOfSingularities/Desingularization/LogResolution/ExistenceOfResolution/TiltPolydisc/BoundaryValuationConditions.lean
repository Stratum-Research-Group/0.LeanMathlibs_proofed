import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistenceOfChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V →
  ∀ (n : ℕ) (S' : Type u) [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (k L : Type u) [CommRing k] [Field L] [Algebra k L]
    (β : S' →+* L) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k L),
    w.R = ⊤ → β (p : S') = 0 → (∀ s, w.v (β s) ≤ 1) →
    0 < w.v (β (∏ l, C'.coord l ^ C'.α l)) → w.v (β (∏ l, C'.coord l ^ C'.α l)) < 1 →
    ∃ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' ∧ ∀ s, V.v (τ' s) = w.v (β s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltLiftOfValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V →
  ∀ (n : ℕ) (S' : Type u) [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (k L : Type u) [CommRing k] [Field L] [Algebra k L]
    (β : S' →+* L) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k L),
    w.R = ⊤ → β (C'.equation p) = 0 → β (p : S') ≠ 0 → (∀ s, w.v (β s) ≤ 1) →
    0 < w.v (β (∏ l, C'.coord l ^ C'.α l)) → w.v (β (∏ l, C'.coord l ^ C'.α l)) < 1 →
    ∃ (j' : S' →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) ∧
      ∀ s, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' s) : ℝ) = w.v (β s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TrdegPreservedAtBoundaryPrime (p : ℕ) : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] (n : ℕ) (S S' B : Type u) [CommRing S]
    [CommRing S'] [CommRing B] [IsDomain B] [Algebra Λ S] [Algebra Λ S'] [Algebra Λ B]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (Φ : S →ₐ[Λ] S') (β : S' →ₐ[Λ] B) (z : Ideal S'),
    (algebraMap Λ S).FiniteType → (algebraMap Λ S').FiniteType →
    (∃ v : S', IsUnit v ∧ Φ (C.equation p) = v * C'.equation p) →
    (∃ w : S', IsUnit w ∧ Φ (∏ i, C.coord i ^ C.α i) = (∏ l, C'.coord l ^ C'.α l) * w) →
    (Ideal.span {C.equation p}).IsPrime → (Ideal.span {(p : S)}).IsPrime →
    Ideal.Quotient.mk (Ideal.span {C.equation p}) (p : S) ≠ 0 →
    (Ideal.span {(p : S')}).IsPrime → ∀ (hz : z.IsPrime), (p : S') ∈ z → (∏ l, C'.coord l ^ C'.α l) ∈ z →
    (letI := hz; ((Ideal.span {C'.equation p}).map (algebraMap S' (Localization.AtPrime z))).IsPrime) →
    (∀ s : S, (∃ m : S', m ∉ z ∧ m * Φ s ∈ Ideal.span {(p : S')}) → s ∈ Ideal.span {(p : S)}) →
    β (C'.equation p) = 0 → (∀ m : S', m ∉ z → IsUnit (β m)) →
    (∀ b : B, ∃ y m : S', m ∉ z ∧ β m * b = β y) →
    (∀ y : S', β y = 0 ↔ ∃ m : S', m ∉ z ∧ m * y ∈ Ideal.span {C'.equation p}) →
    β (p : S') ≠ 0 ∧ Function.Injective (algebraMap Λ B) ∧
      Algebra.trdeg Λ (S ⧸ Ideal.span {C.equation p}) = Algebra.trdeg Λ B

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsJacobianDifferentialRelation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')), L.Φ = Lb.Φ →
    ∃ (Del : S') (M : Matrix (Fin n) (Fin n) S'),
    (∀ (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C₁' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₁ C₁'),
      (C₁ = C ∧ C₁' = C' ∧ HEq L₁ L) ∨ (C₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C ∧ C₁' = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C' ∧ HEq L₁ Lb) →
      ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
        (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₁' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₁' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L₁.Φ (C₁.coord i)) = algebraMap (WittVector p O) _ (j' (L₁.Φ (C₁.coord i))) +
        algebraMap (WittVector p O) _ (j' (L₁.Φ (C₁.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del) ∧
    (∀ i, KaehlerDifferential.D ℤ S' (L.Φ (C.coord i)) = ∑ k, M i k • KaehlerDifferential.D ℤ S' (C'.coord k)) ∧
    M.det * ∏ k, C'.logCoordOrOne k = Del * ∏ i, L.Φ (C.logCoordOrOne i)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
