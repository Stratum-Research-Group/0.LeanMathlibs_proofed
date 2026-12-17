import Desingularization.SemistableReduction.SeriesFamilies.BallTranslationOfTranslatesCoords
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallPresentations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def scaledPositiveDegreePart (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) : MvPowerSeries (Fin N') K' :=
  fun d => if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e' d) H)

theorem coeff_scaledPositiveDegreePart (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) (d : Fin N' →₀ ℕ) : coeff d (scaledPositiveDegreePart i T e' H) =
      if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e' d) H) := rfl

theorem coeff_C_mul_scaledPositiveDegreePart (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) (d : Fin N' →₀ ℕ) : coeff d (C T * scaledPositiveDegreePart i T e' H) =
      if d = 0 then 0 else T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e' d) H) := by
  rw [coeff_C_mul, coeff_scaledPositiveDegreePart]
  split_ifs with hd
  · simp
  · have h1 : 1 ≤ Finsupp.degree d := by
      rcases Nat.eq_zero_or_pos (Finsupp.degree d) with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff d).1 h) hd
      · exact h
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h1]

theorem constantCoeff_scaledPositiveDegreePart (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) : constantCoeff (scaledPositiveDegreePart i T e' H) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaledPositiveDegreePart]; simp

theorem hasCoeffsIn_scaledPositiveDegreePart (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) (y : Subalgebra k K) (z : Subalgebra k K') (hH : HasCoeffsIn (y : Set K) H)
    (hyz : y.map i ≤ z) (hT : T ∈ z) : HasCoeffsIn (z : Set K') (scaledPositiveDegreePart i T e' H) := by
  intro d
  rw [coeff_scaledPositiveDegreePart]
  split_ifs
  · exact z.zero_mem
  · exact z.mul_mem (z.pow_mem hT _) (hyz ⟨_, hH _, rfl⟩)

theorem eq_C_mul_one_add_C_mul_scaledPositiveDegreePart (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ') (f : K)
    (U : MvPowerSeries σ' K) (hU : constantCoeff U = 1) (F : MvPowerSeries (Fin N') K')
    (hF : ∀ d, coeff d F = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e' d) (C f * U))) :
    F = C (i f) * (1 + C T * scaledPositiveDegreePart i T e' U) := by
  classical
  ext d
  rw [hF, coeff_C_mul, coeff_C_mul, map_add, coeff_C_mul_scaledPositiveDegreePart, coeff_one]
  by_cases hd : d = 0
  · subst hd
    simp [coeff_zero_eq_constantCoeff_apply, hU]
  · simp only [hd, if_false, zero_add, map_mul]
    ring

theorem eq_C_add_C_mul_scaledPositiveDegreePart (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ') (f : K)
    (H : MvPowerSeries σ' K) (hH : constantCoeff H = f) (F : MvPowerSeries (Fin N') K')
    (hF : ∀ d, coeff d F = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e' d) H)) :
    F = C (i f) + C T * scaledPositiveDegreePart i T e' H := by
  classical
  ext d
  rw [hF, map_add, coeff_C_mul_scaledPositiveDegreePart, coeff_C]
  by_cases hd : d = 0
  · subst hd
    simp [coeff_zero_eq_constantCoeff_apply, hH]
  · simp [hd]

theorem exists_eq_C_div_mul_of_mapsToUnitMultiple {σ' : Type} (τ : SeriesAlgHom k K σ') (y : Subalgebra k K) (m m' : K) (hm' : m' ≠ 0)
    (h1 : MapsToUnitMultiple (y : Set K) τ m) (h2 : MapsToUnitMultiple (y : Set K) τ m') :
    ∃ U, HasCoeffsIn (y : Set K) U ∧ constantCoeff U = 1 ∧ τ (m / m') = C (m / m') * U := by
  obtain ⟨u, hu, hu1, hum⟩ := h1
  obtain ⟨u', hu', hu1', hum'⟩ := h2
  have hU' : Desingularization.LogRegularModels.IsUnitIn y (constantCoeff u') := by
    rw [hu1']; exact ⟨y.one_mem, one_ne_zero, by simpa using y.one_mem⟩
  obtain ⟨hinv, hmul⟩ := FlattenSeries.hasCoeffsIn_inv_of_isUnit hu' hU'
  refine ⟨u * u'⁻¹, ?_, ?_, ?_⟩
  · intro d
    have := (FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring y (u * u'⁻¹)).2
      (Subring.mul_mem _ ((FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring y u).1 hu) ((FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring y _).1 hinv))
    exact this d
  · rw [map_mul, hu1, MvPowerSeries.constantCoeff_inv, hu1']; simp
  · have hx : m / m' * m' = m := div_mul_cancel₀ m hm'
    have h3 : τ (m / m') * (C m' * u') = C m * u := by rw [← hum', ← map_mul, hx, hum]
    have h4 : (C m' * u') * (C m'⁻¹ * u'⁻¹) = 1 := by
      rw [show (C m' * u') * (C m'⁻¹ * u'⁻¹) = C (m' * m'⁻¹) * (u' * u'⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hm', hmul, map_one, one_mul]
    calc τ (m / m') = τ (m / m') * ((C m' * u') * (C m'⁻¹ * u'⁻¹)) := by rw [h4, mul_one]
      _ = (C m * u) * (C m'⁻¹ * u'⁻¹) := by rw [← mul_assoc, h3]
      _ = C (m / m') * (u * u'⁻¹) := by rw [div_eq_mul_inv, map_mul]; ring

end Desingularization.SemistableReduction.BallFamilies.BallPresentations
