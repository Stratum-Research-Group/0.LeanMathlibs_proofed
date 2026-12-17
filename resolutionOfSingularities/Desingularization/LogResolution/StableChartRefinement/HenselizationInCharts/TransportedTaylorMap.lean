import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExtendedTranslationAutomorphism
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace TransportedTaylorExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.ExpansionCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

noncomputable def equivFieldRange : L ≃ₐ[k] Q.fieldRange := AlgEquiv.ofInjectiveField Q

@[simp] theorem coe_equivFieldRange (f : L) : ((equivFieldRange Q f : Q.fieldRange) : Ω) = Q f := rfl

noncomputable def transportedTaylor (τ : L →ₐ[k] PowerSeries L) : Q.fieldRange →ₐ[k] PowerSeries Q.fieldRange :=
  { toRingHom := (PowerSeries.map (equivFieldRange Q).toRingHom).comp (τ.toRingHom.comp (equivFieldRange Q).symm.toRingHom)
    commutes' := fun c => by
      change PowerSeries.map (equivFieldRange Q).toRingHom (τ ((equivFieldRange Q).symm (algebraMap k _ c))) = _
      rw [AlgEquiv.commutes, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
        PowerSeries.map_C]
      congr 1
      exact (equivFieldRange Q).commutes c }

theorem transportedTaylor_equivFieldRange (τ : L →ₐ[k] PowerSeries L) (f : L) :
    transportedTaylor Q τ (equivFieldRange Q f) = PowerSeries.map (equivFieldRange Q).toRingHom (τ f) := by
  simp [transportedTaylor]

theorem expansionCoeff_transportedTaylor (τ : L →ₐ[k] PowerSeries L) (e : ℕ) (f : L) :
    expansionCoeff (transportedTaylor Q τ) e (equivFieldRange Q f) = Q (PowerSeries.coeff e (τ f)) := by
  simp [expansionCoeff, transportedTaylor_equivFieldRange, PowerSeries.coeff_map]

theorem constantCoeff_transportedTaylor (τ : L →ₐ[k] PowerSeries L) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f' : Q.fieldRange) :
    PowerSeries.constantCoeff (transportedTaylor Q τ f') = f' := by
  obtain ⟨f, rfl⟩ : ∃ f, equivFieldRange Q f = f' := ⟨(equivFieldRange Q).symm f', by simp⟩
  rw [transportedTaylor_equivFieldRange, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; rfl

theorem map_groupLawCoeff {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (c : F) (e e₁ e₂ : ℕ) :
    φ (groupLawCoeff c e e₁ e₂) = groupLawCoeff (φ c) e e₁ e₂ := by
  unfold groupLawCoeff; rw [← MvPolynomial.coeff_map, map_pow]; congr 2; simp

theorem coeff_toPowerSeries_coeff_eq_sum (A : PowerSeriesFlow L) (f : L) (e₁ e₂ : ℕ) :
    PowerSeries.coeff e₂ (A.τ (PowerSeries.coeff e₁ (A.τ f))) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), PowerSeries.coeff e (A.τ f) * groupLawCoeff A.lawc e e₁ e₂ := by
  apply Subtype.val_injective
  have h := A.law f e₁ e₂
  simp only [expansionCoeff] at h
  rw [h]; symm
  refine (map_sum L.val.toRingHom _ _).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_groupLawCoeff]; rfl

theorem expansionCoeff_coeff_transportedTaylor_eq_sum (A : PowerSeriesFlow L) (f' : Q.fieldRange) (e₁ e₂ : ℕ) :
    expansionCoeff (transportedTaylor Q A.τ) e₂ (PowerSeries.coeff e₁ (transportedTaylor Q A.τ f')) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), expansionCoeff (transportedTaylor Q A.τ) e f' * groupLawCoeff ((equivFieldRange Q A.lawc : Q.fieldRange) : Ω) e e₁ e₂ := by
  obtain ⟨f, rfl⟩ : ∃ f, equivFieldRange Q f = f' := ⟨(equivFieldRange Q).symm f', by simp⟩
  have h1 : PowerSeries.coeff e₁ (transportedTaylor Q A.τ (equivFieldRange Q f)) = equivFieldRange Q (PowerSeries.coeff e₁ (A.τ f)) := by
    rw [transportedTaylor_equivFieldRange, PowerSeries.coeff_map]; rfl
  rw [h1, expansionCoeff_transportedTaylor, coeff_toPowerSeries_coeff_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, expansionCoeff_transportedTaylor, coe_equivFieldRange]
  congr 1
  exact map_groupLawCoeff (Q : L →+* Ω) A.lawc e e₁ e₂

end TransportedTaylorExpansion
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
