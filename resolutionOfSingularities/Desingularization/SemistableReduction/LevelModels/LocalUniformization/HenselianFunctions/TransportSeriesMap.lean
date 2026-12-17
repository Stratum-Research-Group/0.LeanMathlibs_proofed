import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowGaussExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace SeriesTransport
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

noncomputable def equivFieldRange : L ≃ₐ[k] Q.fieldRange := AlgEquiv.ofInjectiveField Q

@[simp] theorem coe_equivFieldRange (f : L) : ((equivFieldRange Q f : Q.fieldRange) : Ω) = Q f := rfl

noncomputable def transportSeriesMap (τ : L →ₐ[k] PowerSeries L) : Q.fieldRange →ₐ[k] PowerSeries Q.fieldRange :=
  { toRingHom := (PowerSeries.map (equivFieldRange Q).toRingHom).comp (τ.toRingHom.comp (equivFieldRange Q).symm.toRingHom)
    commutes' := fun c => by
      change PowerSeries.map (equivFieldRange Q).toRingHom (τ ((equivFieldRange Q).symm (algebraMap k _ c))) = _
      rw [AlgEquiv.commutes, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
        PowerSeries.map_C]
      congr 1
      exact (equivFieldRange Q).commutes c }

theorem transportSeriesMap_equivFieldRange (τ : L →ₐ[k] PowerSeries L) (f : L) :
    transportSeriesMap Q τ (equivFieldRange Q f) = PowerSeries.map (equivFieldRange Q).toRingHom (τ f) := by
  simp [transportSeriesMap]

theorem seriesCoeff_transportSeriesMap (τ : L →ₐ[k] PowerSeries L) (e : ℕ) (f : L) :
    seriesCoeff (transportSeriesMap Q τ) e (equivFieldRange Q f) = Q (PowerSeries.coeff e (τ f)) := by
  simp [seriesCoeff, transportSeriesMap_equivFieldRange, PowerSeries.coeff_map]

theorem constantCoeff_transportSeriesMap (τ : L →ₐ[k] PowerSeries L) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f' : Q.fieldRange) :
    PowerSeries.constantCoeff (transportSeriesMap Q τ f') = f' := by
  obtain ⟨f, rfl⟩ : ∃ f, equivFieldRange Q f = f' := ⟨(equivFieldRange Q).symm f', by simp⟩
  rw [transportSeriesMap_equivFieldRange, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; rfl

theorem map_lawCoeff {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (c : F) (e e₁ e₂ : ℕ) :
    φ (lawCoeff c e e₁ e₂) = lawCoeff (φ c) e e₁ e₂ := by
  unfold lawCoeff; rw [← MvPolynomial.coeff_map, map_pow]; congr 2; simp

theorem coeff_toPowerSeries_coeff_eq_sum_compositionCoeff (A : FormalFlow L) (f : L) (e₁ e₂ : ℕ) :
    PowerSeries.coeff e₂ (A.τ (PowerSeries.coeff e₁ (A.τ f))) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), PowerSeries.coeff e (A.τ f) * lawCoeff A.lawc e e₁ e₂ := by
  apply Subtype.val_injective
  have h := A.law f e₁ e₂
  simp only [seriesCoeff] at h
  rw [h]; symm
  refine (map_sum L.val.toRingHom _ _).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_lawCoeff]; rfl

theorem seriesCoeff_transportSeriesMap_coeff_eq_sum (A : FormalFlow L) (f' : Q.fieldRange) (e₁ e₂ : ℕ) :
    seriesCoeff (transportSeriesMap Q A.τ) e₂ (PowerSeries.coeff e₁ (transportSeriesMap Q A.τ f')) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), seriesCoeff (transportSeriesMap Q A.τ) e f' * lawCoeff ((equivFieldRange Q A.lawc : Q.fieldRange) : Ω) e e₁ e₂ := by
  obtain ⟨f, rfl⟩ : ∃ f, equivFieldRange Q f = f' := ⟨(equivFieldRange Q).symm f', by simp⟩
  have h1 : PowerSeries.coeff e₁ (transportSeriesMap Q A.τ (equivFieldRange Q f)) = equivFieldRange Q (PowerSeries.coeff e₁ (A.τ f)) := by
    rw [transportSeriesMap_equivFieldRange, PowerSeries.coeff_map]; rfl
  rw [h1, seriesCoeff_transportSeriesMap, coeff_toPowerSeries_coeff_eq_sum_compositionCoeff, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, seriesCoeff_transportSeriesMap, coe_equivFieldRange]
  congr 1
  exact map_lawCoeff (Q : L →+* Ω) A.lawc e e₁ e₂

end SeriesTransport
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
