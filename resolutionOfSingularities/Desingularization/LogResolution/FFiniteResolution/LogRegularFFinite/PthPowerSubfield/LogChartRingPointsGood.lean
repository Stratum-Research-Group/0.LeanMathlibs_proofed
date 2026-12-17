import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogCoordinatesReparametrization
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix MvPowerSeries Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization
universe u

theorem derivation_eq_zero_of_isGeneratedByPthPowersAndMonomials {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (A : Subalgebra k K) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} (hLG : IsGeneratedByPthPowersAndMonomials A e Q y W)
    (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K) (he : ∀ i, D (e i : K) = 0) (hy : ∀ i, D (y i) = 0)
    (hW : ∀ i, D (W i) = 0) : D = 0 := by
  have hpw : ∀ x : K, D (x ^ p) = 0 := fun x => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hA : ∀ x ∈ A, D x = 0 := by
    intro x hx
    have hx' := hLG hx
    rw [ringExpChar.eq K p] at hx'
    clear hx
    induction hx' using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ((⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact hpw a
      · exact derivation_laurentMonomial_eq_zero D e he a
      · exact hy i
      · exact hW i
    | zero => exact D.map_zero
    | one => exact D.map_one_eq_zero
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | neg u _ hu => rw [map_neg, hu, neg_zero]
    | mul u v _ _ hu hv => rw [Derivation.leibniz, hu, hv, smul_zero, smul_zero, add_zero]
  ext f
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac f
  have h1 : D (a / b * b) = 0 := by rw [div_mul_cancel₀ _ hb0]; exact hA a ha
  rw [Derivation.leibniz, hA b hb, smul_zero, zero_add, smul_eq_mul] at h1
  rw [Derivation.zero_apply]
  exact (mul_eq_zero.1 h1).resolve_left hb0

theorem logChartRingPointsGood_of_logChartRingPBasisTaylorIntegral (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hLA : LogChartRingPBasisTaylorIntegral k) : LogChartRingPointsGood k := by
  intro K _ _ π A r c d e Q y W a₀ hL R hR
  have hL' := hL
  obtain ⟨⟨hfgA, hfrac, -⟩, hfg, hsat, hgen, ⟨hPA, hLG⟩, hdim, ha₀, hord, hrad⟩ := hL'
  obtain ⟨C, φ, h1, h2, h3, h4, htay⟩ := PIndependentReparametrization.exists_logCoordinatesFFinite_reparametrization (p := p) π A r c d e Q y W a₀ hfgA hfg hsat hgen
    hPA hLG hdim ha₀ hord hrad R hR
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact ⟨C, φ, h1, h2, h3, h4, htay (derivation_eq_zero_of_isGeneratedByPthPowersAndMonomials p A hfrac hLG) (hLA K π A r c d e Q y W a₀ hL).2⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
