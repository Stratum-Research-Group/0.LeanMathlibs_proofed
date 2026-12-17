import Desingularization.SemistableReduction.StableCharts.FormalFlowGaussExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace FieldRangeTransport
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LawPowerSeries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

noncomputable def equivFieldRange : L ≃ₐ[k] Q.fieldRange := AlgEquiv.ofInjectiveField Q

@[simp] theorem coe_equivFieldRange (f : L) : ((equivFieldRange Q f : Q.fieldRange) : Ω) = Q f := rfl

noncomputable def transportedSeriesMap (τ : L →ₐ[k] PowerSeries L) : Q.fieldRange →ₐ[k] PowerSeries Q.fieldRange :=
  { toRingHom := (PowerSeries.map (equivFieldRange Q).toRingHom).comp (τ.toRingHom.comp (equivFieldRange Q).symm.toRingHom)
    commutes' := fun c => by
      change PowerSeries.map (equivFieldRange Q).toRingHom (τ ((equivFieldRange Q).symm (algebraMap k _ c))) = _
      rw [AlgEquiv.commutes, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
        PowerSeries.map_C]
      congr 1
      exact (equivFieldRange Q).commutes c }

theorem transportedSeriesMap_equivFieldRange (τ : L →ₐ[k] PowerSeries L) (f : L) :
    transportedSeriesMap Q τ (equivFieldRange Q f) = PowerSeries.map (equivFieldRange Q).toRingHom (τ f) := by
  simp [transportedSeriesMap]

theorem powerSeriesCoeff_transportedSeriesMap (τ : L →ₐ[k] PowerSeries L) (e : ℕ) (f : L) :
    powerSeriesCoeff (transportedSeriesMap Q τ) e (equivFieldRange Q f) = Q (PowerSeries.coeff e (τ f)) := by
  simp [powerSeriesCoeff, transportedSeriesMap_equivFieldRange, PowerSeries.coeff_map]

theorem constantCoeff_transportedSeriesMap (τ : L →ₐ[k] PowerSeries L) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f' : Q.fieldRange) :
    PowerSeries.constantCoeff (transportedSeriesMap Q τ f') = f' := by
  obtain ⟨f, rfl⟩ : ∃ f, equivFieldRange Q f = f' := ⟨(equivFieldRange Q).symm f', by simp⟩
  rw [transportedSeriesMap_equivFieldRange, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; rfl

theorem map_groupLawCoeff {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (c : F) (e e₁ e₂ : ℕ) :
    φ (groupLawCoeff c e e₁ e₂) = groupLawCoeff (φ c) e e₁ e₂ := by
  unfold groupLawCoeff; rw [← MvPolynomial.coeff_map, map_pow]; congr 2; simp

theorem coeff_toPowerSeries_coeff_eq_sum (A : FormalFlow L) (f : L) (e₁ e₂ : ℕ) :
    PowerSeries.coeff e₂ (A.τ (PowerSeries.coeff e₁ (A.τ f))) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), PowerSeries.coeff e (A.τ f) * groupLawCoeff A.lawc e e₁ e₂ := by
  apply Subtype.val_injective
  have h := A.law f e₁ e₂
  simp only [powerSeriesCoeff] at h
  rw [h]; symm
  refine (map_sum L.val.toRingHom _ _).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_groupLawCoeff]; rfl

theorem powerSeriesCoeff_transportedSeriesMap_coeff_eq_sum (A : FormalFlow L) (f' : Q.fieldRange) (e₁ e₂ : ℕ) :
    powerSeriesCoeff (transportedSeriesMap Q A.τ) e₂ (PowerSeries.coeff e₁ (transportedSeriesMap Q A.τ f')) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), powerSeriesCoeff (transportedSeriesMap Q A.τ) e f' * groupLawCoeff ((equivFieldRange Q A.lawc : Q.fieldRange) : Ω) e e₁ e₂ := by
  obtain ⟨f, rfl⟩ : ∃ f, equivFieldRange Q f = f' := ⟨(equivFieldRange Q).symm f', by simp⟩
  have h1 : PowerSeries.coeff e₁ (transportedSeriesMap Q A.τ (equivFieldRange Q f)) = equivFieldRange Q (PowerSeries.coeff e₁ (A.τ f)) := by
    rw [transportedSeriesMap_equivFieldRange, PowerSeries.coeff_map]; rfl
  rw [h1, powerSeriesCoeff_transportedSeriesMap, coeff_toPowerSeries_coeff_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, powerSeriesCoeff_transportedSeriesMap, coe_equivFieldRange]
  congr 1
  exact map_groupLawCoeff (Q : L →+* Ω) A.lawc e e₁ e₂

end FieldRangeTransport
end Desingularization.SemistableReduction.FormalFlows
