import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RescaledDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RestrictedPowerSeriesFiniteSupport

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_eq_of_rescaled_decomposition (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) {n : ℕ} (π₀ ρ : O)
    (hπ : V.v π₀ < 1) (hρ : ρ ≠ 0) (h f : MvPowerSeries (Fin n) (WittVector p O)) (a : O)
    (Gp Kp : MvPolynomial (Fin n) (WittVector p O)) (D N : ℕ)
    (hDG : ∀ I ∈ Gp.support, totalDegree I ≤ D)
    (hDK : ∀ I ∈ Kp.support, totalDegree I ≤ D)
    (hid : algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ ^ D) * f =
        algebraMap (WittVector p O) _ (WittVector.teichmuller p a) *
          (rescaleHomogenize ρ D Gp : MvPowerSeries (Fin n) (WittVector p O)) +
        algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ ^ D) *
          (f - restrictSupport {I | totalDegree I < N} f) +
        distinguishedPowerSeries π₀ h * (rescaleHomogenize ρ D Kp : MvPowerSeries (Fin n) (WittVector p O)) +
        algebraMap (WittVector p O) _ (WittVector.teichmuller p π₀) *
          (h - restrictSupport {I | totalDegree I < N} h) *
          (rescaleHomogenize ρ D Kp : MvPowerSeries (Fin n) (WittVector p O)))
    (β : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V (fun j => ρ * β j) ψ) :
    untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) = untiltNorm V (ψ (distinguishedPowerSeries π₀ h))
      (WittVector.teichmuller p a *
          MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Gp +
        (ψ (f - restrictSupport {I | totalDegree I < N} f) +
          WittVector.teichmuller p π₀ * ψ (h - restrictSupport {I | totalDegree I < N} h) *
            MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Kp)) := by
  have := isDomain V
  obtain ⟨hd, -⟩ := isDistinguished_and_untiltNorm_p_le V hN hD π₀ hπ h ψ
  obtain ⟨hT, hM, -, -, hZ, -, hC, -⟩ := hN _ hd
  have hev : ∀ Q : MvPolynomial (Fin n) (WittVector p O),
      ψ (Q : MvPowerSeries (Fin n) (WittVector p O)) =
        MvPolynomial.aeval (fun j => WittVector.teichmuller p (ρ * β j)) Q := by
    intro Q
    have hx : (fun i => ψ (X i)) = fun j => WittVector.teichmuller p (ρ * β j) :=
      funext hψ.2
    rw [PowerSeriesTruncation.map_coe_mvPolynomial_eq_aeval, hx]
  have e := congrArg ψ hid
  simp only [map_add, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply] at e
  rw [hev, hev, aeval_rescaleHomogenize ρ D Gp hDG, aeval_rescaleHomogenize ρ D Kp hDK] at e
  refine hC _ _ ((hZ _).1 ?_)
  set E := ψ f - (WittVector.teichmuller p a *
      MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Gp +
      (ψ (f - restrictSupport {I | totalDegree I < N} f) +
        WittVector.teichmuller p π₀ * ψ (h - restrictSupport {I | totalDegree I < N} h) *
        MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Kp)) with hEdef
  have hE0 : WittVector.teichmuller p ρ ^ D * E =
      ψ (distinguishedPowerSeries π₀ h) * (WittVector.teichmuller p ρ ^ D *
        MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Kp) := by
    rw [hEdef]
    linear_combination e
  have h1 := (hZ (WittVector.teichmuller p ρ ^ D * E)).2 (by
    rw [hE0]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [hM, ← map_pow, hT, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd (V.eq_zero _ h1) (pow_ne_zero _ hρ)
  · exact h1

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint
