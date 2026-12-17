import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianNormBoundConditions
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianNormBoundOnPolydisc (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (Del : S') (T : Finset S) (γ : Fin n → ℕ) (I : Finset (Fin n))
    (δ : Fin n → ℕ) (f₀ : S),
    (∀ l, l ∉ C'.xs → δ l = 0) → (∀ s : S, L.Φ s ∈ Ideal.span {C'.equation p} → s ∈ Ideal.span {C.equation p}) →
    f₀ ∈ T → (∀ f ∈ T, ∃ c : S', L.Φ f - L.Φ f₀ * c ∈ Ideal.span {C'.equation p}) →
    (∀ s' : S', ∃ (m : ℕ) (u : S') (a a₁ : S), IsUnit (Ideal.Quotient.mk (Ideal.span {C'.equation p}) u) ∧
      L.Φ f₀ ^ m * u - L.Φ a₁ ∈ Ideal.span {C'.equation p} ∧ L.Φ f₀ ^ m * u * s' - L.Φ a ∈ Ideal.span {C'.equation p} ∧
      ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) →
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j a) : ℝ) ≤ (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j f) : ℝ)) ^ m ∧
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j a₁) : ℝ) ≤ (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j f) : ℝ)) ^ m) →
    (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del) →
    (∀ (j j'' : S →+* WittVector p O) (τ₀ τ₀'' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j'' τ₀'' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j'' (C.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) C j j''
        (fun i => if i ∈ I then (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ γ l)) : ℝ) else 1) →
      (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' (C.equation p)) (j'' f) : ℝ)) = ⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j f) : ℝ)) →
    (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) →
      (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ f)) : ℝ)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l))) →
    ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ^ I.card ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' Del)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsRescaledPowerSeriesSection (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (Del : S') (T : Finset S) (γ : Fin n → ℕ) (I : Finset (Fin n))
    (δ : Fin n → ℕ) (f₀ : S),
    (∀ l, l ∉ C'.xs → δ l = 0) → (∀ s : S, L.Φ s ∈ Ideal.span {C'.equation p} → s ∈ Ideal.span {C.equation p}) →
    f₀ ∈ T → (∀ f ∈ T, ∃ c : S', L.Φ f - L.Φ f₀ * c ∈ Ideal.span {C'.equation p}) →
    (∀ s' : S', ∃ (m : ℕ) (u : S') (a a₁ : S), IsUnit (Ideal.Quotient.mk (Ideal.span {C'.equation p}) u) ∧
      L.Φ f₀ ^ m * u - L.Φ a₁ ∈ Ideal.span {C'.equation p} ∧ L.Φ f₀ ^ m * u * s' - L.Φ a ∈ Ideal.span {C'.equation p} ∧
      ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) →
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j a) : ℝ) ≤ (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j f) : ℝ)) ^ m ∧
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j a₁) : ℝ) ≤ (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j f) : ℝ)) ^ m) →
    (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del) →
    (∀ (j j'' : S →+* WittVector p O) (τ₀ τ₀'' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j'' τ₀'' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j'' (C.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) C j j''
        (fun i => if i ∈ I then (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ γ l)) : ℝ) else 1) →
      (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j'' (C.equation p)) (j'' f) : ℝ)) = ⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j f) : ℝ)) →
    (∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) →
      (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ f)) : ℝ)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l))) →
    ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) →
    ∀ (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
      (ρ : Fin n → O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C (j'.comp L.Φ) J → J (C.equation p) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h → V.v π₀ < 1 → (∀ i, ρ i ≠ 0) →
      (∀ i, V.v (ρ i) = if i ∈ I then _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) else 1) →
      ∃ σ : S' →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}),
        (∀ s, σ (L.Φ s) = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J s))) ∧ σ (C'.equation p) = 0 ∧
        (∀ (s' : S') (g : MvPowerSeries (Fin n) (WittVector p O)), Ideal.Quotient.mk _ g = σ s' →
          MvPowerSeries.constantCoeff g - j' s' ∈ Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) ∧
        (∀ i ∈ C'.xs, ∀ (ε : Fin n → O)
          (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
          (g : MvPowerSeries (Fin n) (WittVector p O)),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → Ideal.Quotient.mk _ g = σ (C'.coord i) →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h))) (ψ g - j' (C'.coord i)) ≤ V.v (τ' i))

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianNormBoundConditions
