import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ResidueClassAvoidance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaClosedBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaUnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RestrictedPowerSeriesFiniteSupport

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_le_max (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hd : IsDistinguished V ξ)
    (x : WittVector p O) :
    untiltNorm V ξ x ≤ max (V.v (x.coeff 0)) (untiltNorm V ξ (p : WittVector p O)) := by
  obtain ⟨hT, hM, hU, -, -, hL, -⟩ := hN ξ hd
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PowerSeriesTruncation.sub_teichmuller_coeff_zero_mem_span_p x)
  have e : x = WittVector.teichmuller p (x.coeff 0) + y * (p : WittVector p O) := by
    rw [hy]; ring
  calc untiltNorm V ξ x ≤ max (untiltNorm V ξ (WittVector.teichmuller p (x.coeff 0)))
        (untiltNorm V ξ (y * (p : WittVector p O))) := by
        have h0 := hU (WittVector.teichmuller p (x.coeff 0)) (y * (p : WittVector p O))
        rwa [← e] at h0
    _ ≤ max (V.v (x.coeff 0)) (untiltNorm V ξ (p : WittVector p O)) := by
        rw [hT, hM]
        exact max_le_max le_rfl (mul_le_of_le_one_left zero_le (hL y))

theorem untiltNorm_eq_one_of_valuation_coeff_zero (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hd : IsDistinguished V ξ)
    (x : WittVector p O)
    (h1 : V.v (x.coeff 0) = 1) (hp : untiltNorm V ξ (p : WittVector p O) < 1) : untiltNorm V ξ x = 1 := by
  obtain ⟨hT, hM, hU, -, -, hL, -⟩ := hN ξ hd
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PowerSeriesTruncation.sub_teichmuller_coeff_zero_mem_span_p x)
  refine le_antisymm (hL x) ?_
  have e : WittVector.teichmuller p (x.coeff 0) = x + (-y) * (p : WittVector p O) := by
    rw [neg_mul, hy]; ring
  have h2 : untiltNorm V ξ ((-y) * (p : WittVector p O)) < 1 := by
    rw [hM]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hL _)) hp
  have h3 := hU x ((-y) * (p : WittVector p O))
  rw [← e, hT, h1] at h3
  by_contra hc
  exact absurd (lt_of_le_of_lt h3 (max_lt (lt_of_not_ge hc) h2)) (lt_irrefl 1)

theorem untiltNorm_add_eq_of_lt (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hd : IsDistinguished V ξ)
    (Y R : WittVector p O)
    (hR : untiltNorm V ξ R < untiltNorm V ξ Y) : untiltNorm V ξ (Y + R) = untiltNorm V ξ Y := by
  obtain ⟨-, hM, hU, -, -, -, -, -, -, hUn, -⟩ := hN ξ hd
  refine le_antisymm ((hU Y R).trans (max_le le_rfl hR.le)) ?_
  have hn : untiltNorm V ξ (-R) = untiltNorm V ξ R := by
    rw [show -R = (-1) * R by ring, hM, hUn _ isUnit_one.neg, one_mul]
  have h := hU (Y + R) (-R)
  rw [add_neg_cancel_right, hn] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd (lt_of_le_of_lt h' hR) (lt_irrefl _)

theorem isDistinguished_and_untiltNorm_p_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) {n : ℕ} (π₀ : O)
    (hπ : V.v π₀ < 1) (h : MvPowerSeries (Fin n) (WittVector p O))
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) ∧ untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (p : WittVector p O) ≤ V.v π₀ := by
  have hd : IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := by rw [PowerSeriesTruncation.map_distinguishedPowerSeries]; exact hD π₀ (ψ h) hπ
  refine ⟨hd, ?_⟩
  obtain ⟨hT, hM, -, -, -, hL, hC, -⟩ := hN _ hd
  have e := hC (p : WittVector p O) (WittVector.teichmuller p π₀ * ψ h) (by
    rw [show (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h = ψ (distinguishedPowerSeries π₀ h) by
      rw [PowerSeriesTruncation.map_distinguishedPowerSeries]]
    exact Ideal.mem_span_singleton_self _)
  rw [e, hM, hT]
  exact mul_le_of_le_one_right zero_le (hL _)

theorem restrictSupport_rescaleByTeichmuller {n : ℕ} (S : Set (Fin n →₀ ℕ)) (ρ : O)
    (F : MvPowerSeries (Fin n) (WittVector p O)) :
    restrictSupport S (rescaleByTeichmuller ρ F) = rescaleByTeichmuller ρ (restrictSupport S F) := by
  ext I
  rw [coeff_restrictSupport, coeff_rescaleByTeichmuller, coeff_rescaleByTeichmuller, coeff_restrictSupport]
  split_ifs <;> simp

theorem rescaleByTeichmuller_injective (V : PerfectCompleteValuation p O) {n : ℕ} {ρ : O} (hρ : ρ ≠ 0)
    {F F' : MvPowerSeries (Fin n) (WittVector p O)}
    (h : rescaleByTeichmuller ρ F = rescaleByTeichmuller ρ F') : F = F' := by
  have := isDomain V
  refine MvPowerSeries.ext fun I => ?_
  have h1 := congrArg (coeff I) h
  rw [coeff_rescaleByTeichmuller, coeff_rescaleByTeichmuller] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (teichmuller_ne_zero hρ)) h1

theorem exists_mvPolynomial_coe_eq_of_hasFiniteSupport {n : ℕ} (G : MvPowerSeries (Fin n) (WittVector p O)) (hG : HasFiniteSupport G) :
    ∃ P : MvPolynomial (Fin n) (WittVector p O),
      (P : MvPowerSeries (Fin n) (WittVector p O)) = G := by
  classical
  refine ⟨∑ I ∈ hG.toFinset, MvPolynomial.monomial I (coeff I G), ?_⟩
  refine MvPowerSeries.ext fun I => ?_
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hI
  · rfl
  · by_contra hc
    exact hI ((Set.Finite.mem_toFinset hG).2 fun h0 => hc h0.symm)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint
