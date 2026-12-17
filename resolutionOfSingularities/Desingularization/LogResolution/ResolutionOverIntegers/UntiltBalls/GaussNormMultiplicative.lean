import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormAttained
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace GaussNormMultiplicativity

variable (V : PerfectCompleteValuation p O) {n : ℕ}

lemma gaussNorm_mul_eq_one {π₀ : O} {h' x y : MvPowerSeries (Fin n) (WittVector p O)} (hπ : V.v π₀ < 1)
    (hh' : IsRestricted V h') (hx : IsRestricted V x) (hy : IsRestricted V y)
    (hNx : gaussNorm V (pSubTeichmullerMul π₀ h') x = 1) (hNy : gaussNorm V (pSubTeichmullerMul π₀ h') y = 1) :
    gaussNorm V (pSubTeichmullerMul π₀ h') (x * y) = 1 := by
  have hxy := isRestricted_mul V hx hy
  refine le_antisymm (gaussNorm_le_one V hxy) ?_
  by_contra hlt
  push Not at hlt
  have hne : ((fun a => V.v a) '' {a | MemSpanTeichmullerAdd V (pSubTeichmullerMul π₀ h') a (x * y)}).Nonempty :=
    ⟨_, 1, memSpanTeichmullerAdd_one V hxy, rfl⟩
  rw [gaussNorm_eq_sInf] at hlt
  obtain ⟨_, ⟨c, hc, rfl⟩, hc1⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨c', hJc', hc'π, hc'1⟩ : ∃ c', MemSpanTeichmullerAdd V (pSubTeichmullerMul π₀ h') c' (x * y) ∧ c' ∣ π₀ ∧
      V.v c' < 1 := by
    by_cases hcπ : V.v c ≤ V.v π₀
    · exact ⟨π₀, memSpanTeichmullerAdd_mono V hc hcπ, dvd_refl _, hπ⟩
    · push Not at hcπ
      exact ⟨c, hc, V.dvd_of_le π₀ c hcπ.le, hc1⟩
  obtain ⟨g', k', -, -, hgk⟩ := hJc'
  have hred : ∀ I, V.v ((WittVector.constantCoeff : WittVector p O →+* O)
      (MvPowerSeries.coeff I (x * y))) < 1 := fun I =>
    lt_of_le_of_lt (UntiltDomain.v_le_of_dvd V (dvd_coeff_zero_coeff_of_eq_teichmuller_mul_add hc'π hgk I)) hc'1
  have := valLtOneIdeal_isPrime V
  let φ : WittVector p O →+* O ⧸ valLtOneIdeal V :=
    (Ideal.Quotient.mk (valLtOneIdeal V)).comp (WittVector.constantCoeff : WittVector p O →+* O)
  have hmap : MvPowerSeries.map φ (x * y) = 0 := by
    ext I
    rw [MvPowerSeries.coeff_map, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hred I)
  rw [map_mul] at hmap
  have hz : ∀ f : MvPowerSeries (Fin n) (WittVector p O), IsRestricted V f →
      MvPowerSeries.map φ f = 0 → gaussNorm V (pSubTeichmullerMul π₀ h') f < 1 := fun f hf h0 =>
    gaussNorm_lt_one_of_valuation_coeff_zero_lt_one V hπ hh' hf (fun I => by
      have := congrArg (MvPowerSeries.coeff I) h0
      rw [MvPowerSeries.coeff_map, map_zero] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this)
  rcases mul_eq_zero.1 hmap with h | h
  · exact absurd (hz x hx h) (by rw [hNx]; exact lt_irrefl 1)
  · exact absurd (hz y hy h) (by rw [hNy]; exact lt_irrefl 1)

end GaussNormMultiplicativity

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormMultiplicativity in
theorem gaussNormMultiplicative_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) :
    GaussNormMultiplicative V n := by
  intro π₀ ρ h g₁ g₂ hπ _hρ0 hρ hg1 hg2
  rw [rescaleByTeichmuller_distinguishedPowerSeries]
  have hh' : IsRestricted V (rescaleByTeichmuller ρ h) := isRestricted_rescaleByTeichmuller V hρ h
  have hξc : ∀ e : O, e ≠ 0 → ∀ z, MvPowerSeries.constantCoeff (pSubTeichmullerMul π₀ (rescaleByTeichmuller ρ h)) * z ∈
      Ideal.span {WittVector.teichmuller p e} → z ∈ Ideal.span {WittVector.teichmuller p e} := by
    intro e he z hz
    have hc : MvPowerSeries.constantCoeff (pSubTeichmullerMul π₀ (rescaleByTeichmuller ρ h)) =
        (p : WittVector p O) - WittVector.teichmuller p π₀ *
          MvPowerSeries.constantCoeff (rescaleByTeichmuller ρ h) := by
      rw [pSubTeichmullerMul, map_sub, map_mul, algebraMap_eq_C, algebraMap_eq_C, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_C]
    rw [hc] at hz
    exact mem_span_teichmuller_of_distinguished_mul_mem V hN (hD π₀ _ hπ) he hz
  have hg12 := isRestricted_mul V hg1 hg2
  by_cases h1 : gaussNorm V (pSubTeichmullerMul π₀ (rescaleByTeichmuller ρ h)) g₁ = 0
  · rw [h1, zero_mul]
    exact le_antisymm (h1 ▸ gaussNorm_mul_le_left V hg1 hg2) zero_le
  by_cases h2 : gaussNorm V (pSubTeichmullerMul π₀ (rescaleByTeichmuller ρ h)) g₂ = 0
  · rw [h2, mul_zero, mul_comm]
    exact le_antisymm (h2 ▸ gaussNorm_mul_le_left V hg2 hg1) zero_le
  obtain ⟨k1, hk1⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 h1) hπ
  obtain ⟨k2, hk2⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 h2) hπ
  obtain ⟨c1, ⟨g1', q1, hg1', hq1, he1⟩, hv1⟩ := exists_memSpanTeichmullerAdd_valuation_eq_gaussNorm V hh' hξc k1 g₁ hg1 hk1
  obtain ⟨c2, ⟨g2', q2, hg2', hq2, he2⟩, hv2⟩ := exists_memSpanTeichmullerAdd_valuation_eq_gaussNorm V hh' hξc k2 g₂ hg2 hk2
  have hc1 : c1 ≠ 0 := by rintro rfl; rw [map_zero] at hv1; exact h1 hv1.symm
  have hc2 : c2 ≠ 0 := by rintro rfl; rw [map_zero] at hv2; exact h2 hv2.symm
  have hone1 : gaussNorm V (pSubTeichmullerMul π₀ (rescaleByTeichmuller ρ h)) g1' = 1 := by
    have hN1 := gaussNorm_teichmuller_mul_add V hc1 (hξc c1 hc1) hg1 hg1' hq1 he1
    rw [← hv1] at hN1
    exact (mul_eq_left₀ (by rw [hv1]; exact h1)).1 hN1.symm
  have hone2 : gaussNorm V (pSubTeichmullerMul π₀ (rescaleByTeichmuller ρ h)) g2' = 1 := by
    have hN2 := gaussNorm_teichmuller_mul_add V hc2 (hξc c2 hc2) hg2 hg2' hq2 he2
    rw [← hv2] at hN2
    exact (mul_eq_left₀ (by rw [hv2]; exact h2)).1 hN2.symm
  have hprod : g₁ * g₂ =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p (c1 * c2)) * (g1' * g2') +
      pSubTeichmullerMul π₀ (rescaleByTeichmuller ρ h) * (algebraMap (WittVector p O) _ (WittVector.teichmuller p c1) * g1' * q2
        + q1 * g₂) := by
    simp only [map_mul]
    linear_combination g₂ * he1 +
      (algebraMap (WittVector p O) _ (WittVector.teichmuller p c1) * g1') * he2
  have hK : IsRestricted V (algebraMap (WittVector p O) _ (WittVector.teichmuller p c1) * g1' * q2
      + q1 * g₂) :=
    isRestricted_add V (isRestricted_mul V (isRestricted_mul V (isRestricted_algebraMap V _) hg1') hq2) (isRestricted_mul V hq1 hg2)
  have hc12 : c1 * c2 ≠ 0 := by
    have := UntiltDomain.isDomain V
    exact mul_ne_zero hc1 hc2
  rw [gaussNorm_teichmuller_mul_add V hc12 (hξc _ hc12) hg12 (isRestricted_mul V hg1' hg2') hK hprod,
    gaussNorm_mul_eq_one V hπ hh' hg1' hg2' hone1 hone2, map_mul, hv1, hv2, mul_one]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
