import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.UntiltPointFactorization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltValuationSubring
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UniqueEmbedding
set_option synthInstance.maxHeartbeats 200000

section
section

open IsLocalRing

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_unique_embedding (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    [CommRing kb] [Field Kb] [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') (z : Ideal S')
    {B LL : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [Field LL] [Algebra B LL] [IsFractionRing B LL]
    (ψ : S' →+* B) (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom (C'.equation p) z ψ) (ιK : K →+* LL)
    (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
    (hx0 : ∀ i ∈ C'.xs, ψ (C'.coord i) ≠ 0) (hxα : ψ (∏ l, C'.coord l ^ C'.α l) ∈ maximalIdeal B)
    (hOne : ∀ (j₁ j₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j₁ τ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j₂ τ₂ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₁ (C'.equation p)) → Ideal.span {j₂ (C'.equation p)} = Ideal.span {j₁ (C'.equation p)} →
      (∀ s : D.S, j₁ (L.Φ s) - j₂ (L.Φ s) ∈ Ideal.span {j₁ (C'.equation p)}) →
      ∀ s' : S', j₁ s' - j₂ s' ∈ Ideal.span {j₁ (C'.equation p)})
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ)] (e : K →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) :
    letI := ιK.toAlgebra; letI := e.toAlgebra
    ∀ sg₁ sg₂ : LL →ₐ[K] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ,
      (∀ b : B, sg₁ (algebraMap B LL b) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ) →
      (∀ b ∈ maximalIdeal B, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ).valuation (sg₁ (algebraMap B LL b)) < 1) →
      (∀ b : B, sg₂ (algebraMap B LL b) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ) →
      (∀ b ∈ maximalIdeal B, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ).valuation (sg₂ (algebraMap B LL b)) < 1) →
      sg₁ = sg₂ := by
  letI := ιK.toAlgebra
  letI := e.toAlgebra
  intro sg₁ sg₂ h1B h1q h2B h2q
  let eι := RingEquiv.ofBijective D.ι hι
  let ρ : D.S →+* K := D.R.val.toRingHom.comp (eι.symm.toRingHom.comp (Ideal.Quotient.mk _))
  have hcomm : ∀ s : D.S, algebraMap B LL (ψ (L.Φ s)) = algebraMap K LL (ρ s) := by
    intro s
    have h := hιK (eι.symm (Ideal.Quotient.mk _ s)) s (by
      show eι (eι.symm _) = _
      rw [RingEquiv.apply_symm_apply])
    rw [← h]
    rfl
  have hloc : ∀ b : B, ∃ (y m : S'), IsUnit (ψ m) ∧ ψ m * b = ψ y := by
    intro b
    obtain ⟨y, m, hm, h⟩ := hBz.2.1 b
    exact ⟨y, m, hBz.2.2.1 m hm, h⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltPointFactorization_of_liftExists V (fun n S _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsLiftOfUntiltPoint V n S) hAC D.n D.S S' B K LL ξ C' L.Φ ψ ρ (maximalIdeal B)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring V hξ) hξ (maximalIdeal.isMaximal B).isPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.mem_untiltValuationSubring_iff V hξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltValuationSubring.untiltValuationSubring_valuation_lt_one_iff V hξ) hcomm hloc hBz.1 hx0 hxα hOne
    sg₁ sg₂ h1B h1q h2B h2q

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UniqueEmbedding
