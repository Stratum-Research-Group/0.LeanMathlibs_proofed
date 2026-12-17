import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PowerSeriesQuotientEval
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

namespace PowerSeriesQuotientEval

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {n : ℕ}

theorem untiltNorm_eq_of_constantCoeff_eq_of_le {T : Type u} [CommRing T] {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)}
    (θ : T →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}) (hv : Vp.v π₀ < 1) {l : ℕ}
    (f : Fin (l + 1) → T) (a : O) (ha : a ≠ 0)
    (hpts : ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : Fin (l + 1) → MvPowerSeries (Fin n) (WittVector p O)), IsOpenUnitBallPoint Vp ε ψ →
      (∀ i, Ideal.Quotient.mk _ (g i) = θ (f i)) → ∀ i, untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ (g i)) ≤ Vp.v a)
    (hcen : ∀ g₀ : MvPowerSeries (Fin n) (WittVector p O), Ideal.Quotient.mk _ g₀ = θ (f 0) →
      untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff g₀) = Vp.v a) :
    ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : Fin (l + 1) → MvPowerSeries (Fin n) (WittVector p O)), IsOpenUnitBallPoint Vp ε ψ →
      (∀ i, Ideal.Quotient.mk _ (g i) = θ (f i)) →
      untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ (g 0)) = Vp.v a ∧ ∀ i, untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ (g i)) ≤ Vp.v a := by
  intro ε ψ g hψ hg
  refine ⟨?_, hpts ε ψ g hψ hg⟩
  have hW := ChartDistanceProperties.windowLemmaUnitBall Vp n π₀ h (g 0) a hv ha (fun ε' ψ' hψ' => hpts ε' ψ' g hψ' hg 0)
  obtain ⟨u, k, hk⟩ := Ideal.mem_span_pair.1 hW
  have hξ0 : IsDistinguished Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) := by
    rw [distinguishedPowerSeries, map_sub, map_mul]; simp only [MvPowerSeries.constantCoeff_C, map_natCast, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact isDistinguishedSubTeichmuller Vp π₀ _ hv
  have hN0 := ChartDistanceProperties.untiltNormIsValuation Vp _ hξ0
  have hc := hcen (g 0) (hg 0)
  rw [← hk, map_add, map_mul, map_mul] at hc
  have hmem : MvPowerSeries.constantCoeff k * MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h) ∈
      Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)} := Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  rw [hN0.2.2.2.2.2.2.1 _ _ (by rw [add_sub_cancel_left]; exact hmem), hN0.2.1] at hc
  have hca : MvPowerSeries.constantCoeff (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p a)) = WittVector.teichmuller p a := by
    simp [MvPowerSeries.algebraMap_apply]
  rw [hca, hN0.1] at hc
  have hva : Vp.v a ≠ 0 := fun h0 => ha (Vp.eq_zero _ h0)
  have hu1 : untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff u) = 1 := by
    have := hc
    rwa [mul_eq_right₀ hva] at this
  obtain ⟨w, k', hw, hwk⟩ := ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal Vp n π₀ h u hv hu1
  have hξ : IsDistinguished Vp (ψ (distinguishedPowerSeries π₀ h)) := by
    rw [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes, AlgHom.commutes]
    exact isDistinguishedSubTeichmuller Vp π₀ _ hv
  have hN := ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  have e : ψ (g 0) - WittVector.teichmuller p a * ψ w ∈ Ideal.span {ψ (distinguishedPowerSeries π₀ h)} := by
    rw [← hk, hwk]
    have : ψ ((w + distinguishedPowerSeries π₀ h * k') * algebraMap (WittVector p O) _ (WittVector.teichmuller p a) + k * distinguishedPowerSeries π₀ h) -
        WittVector.teichmuller p a * ψ w = ψ (distinguishedPowerSeries π₀ h) * (ψ k' * WittVector.teichmuller p a + ψ k) := by
      simp only [map_add, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]; ring
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [hN.2.2.2.2.2.2.1 _ _ e, hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 _ (hw.map ψ), mul_one]

end
end PowerSeriesQuotientEval
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
