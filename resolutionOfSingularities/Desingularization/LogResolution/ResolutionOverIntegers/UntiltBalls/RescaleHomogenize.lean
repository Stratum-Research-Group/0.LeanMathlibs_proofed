import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GenericPointRestricted
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RestrictedPowerSeriesFiniteSupport

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def rescaleHomogenize {n : ℕ} (ρ : O) (D : ℕ) (G : MvPolynomial (Fin n) (WittVector p O)) :
    MvPolynomial (Fin n) (WittVector p O) :=
  ∑ I ∈ G.support,
    MvPolynomial.monomial I (WittVector.teichmuller p ρ ^ (D - totalDegree I) * G.coeff I)

theorem coeff_rescaleHomogenize {n : ℕ} (ρ : O) (D : ℕ) (G : MvPolynomial (Fin n) (WittVector p O))
    (I : Fin n →₀ ℕ) :
    (rescaleHomogenize ρ D G).coeff I =
      if I ∈ G.support then WittVector.teichmuller p ρ ^ (D - totalDegree I) * G.coeff I else 0 := by
  rw [rescaleHomogenize, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

theorem rescaleByTeichmuller_rescaleHomogenize {n : ℕ} (ρ : O) (D : ℕ) (G : MvPolynomial (Fin n) (WittVector p O))
    (hD : ∀ I ∈ G.support, totalDegree I ≤ D) :
    rescaleByTeichmuller ρ (rescaleHomogenize ρ D G : MvPowerSeries (Fin n) (WittVector p O)) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ ^ D) *
        (G : MvPowerSeries (Fin n) (WittVector p O)) := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_rescaleByTeichmuller, coeff_algebraMap_mul, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_rescaleHomogenize]
  split_ifs with hI
  · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hD I hI)]
  · rw [MvPolynomial.mem_support_iff, not_not] at hI
    rw [hI, mul_zero, mul_zero]

theorem prod_mul_pow_eq_pow_totalDegree_mul {n : ℕ} (c : WittVector p O) (x : Fin n → WittVector p O)
    (I : Fin n →₀ ℕ) :
    (I.prod fun j k => (c * x j) ^ k) = c ^ totalDegree I * I.prod fun j k => x j ^ k := by
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, totalDegree,
    Finsupp.sum]

theorem aeval_rescaleHomogenize {n : ℕ} (ρ : O) (D : ℕ) (G : MvPolynomial (Fin n) (WittVector p O))
    (hD : ∀ I ∈ G.support, totalDegree I ≤ D) (β : Fin n → O) :
    MvPolynomial.aeval (fun j => WittVector.teichmuller p (ρ * β j)) (rescaleHomogenize ρ D G) =
      WittVector.teichmuller p ρ ^ D *
        MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) G := by
  conv_rhs => rw [G.as_sum]
  simp only [rescaleHomogenize, map_sum, MvPolynomial.aeval_monomial, Finset.mul_sum, map_mul, prod_mul_pow_eq_pow_totalDegree_mul,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun I hI => ?_
  have e : WittVector.teichmuller p ρ ^ D =
      WittVector.teichmuller p ρ ^ (D - totalDegree I) * WittVector.teichmuller p ρ ^ totalDegree I := by
    rw [← pow_add, Nat.sub_add_cancel (hD I hI)]
  rw [e]
  ring

theorem apply_sub_restrictSupport_mem_span_pow (V : PerfectCompleteValuation p O) {n : ℕ} (hE : ExistsBallPoint V n) (hU : BallPointUnique V n) {ρ' : O}
    (hρ'1 : V.v ρ' < 1) (N : ℕ) (F : MvPowerSeries (Fin n) (WittVector p O)) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) (hlt : ∀ j, V.v (ε j) < V.v ρ') :
    ψ (F - restrictSupport {I | totalDegree I < N} F) ∈ Ideal.span {WittVector.teichmuller p (ρ' ^ N)} := by
  have hd : ∀ j, ∃ b, ε j = ρ' * b := fun j => V.dvd_of_le _ _ (hlt j).le
  choose β hβ using hd
  have hβ1 : ∀ j, V.v (β j) < 1 := by
    intro j
    by_contra hc
    have h2 := hlt j
    rw [hβ j, map_mul] at h2
    exact absurd h2 (not_lt.2 (le_mul_of_one_le_right zero_le (not_lt.1 hc)))
  obtain ⟨ψ', hψ'⟩ := hE β hβ1
  have hχ : IsOpenUnitBallPoint V ε (ψ'.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom ρ')) := by
    refine ⟨hψ.1, fun j => ?_⟩
    rw [AlgHom.comp_apply, DistinguishedPowerSeriesRescaling.scaleAlgHom_apply, DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_X, map_mul,
      AlgHom.commutes, hψ'.2 j, Algebra.algebraMap_self, RingHom.id_apply, hβ j, map_mul]
  rw [hU ε ψ _ hψ hχ, AlgHom.comp_apply, DistinguishedPowerSeriesRescaling.scaleAlgHom_apply]
  obtain ⟨-, -, hsc⟩ := rescaleByTeichmuller_eq_restrictSupport_add_tailDiv V N hρ'1 (show ρ' ^ N = ρ' ^ N * 1 by ring) F
  have e : rescaleByTeichmuller ρ' (F - restrictSupport {I | totalDegree I < N} F) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ' ^ N)) * tailDiv ρ' 1 N F := by
    rw [map_sub, ← restrictSupport_rescaleByTeichmuller]
    linear_combination hsc
  rw [e, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint
