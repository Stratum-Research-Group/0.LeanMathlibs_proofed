import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.KummerCovers.ToricCharts.ToricIdeal

open AddMonoidAlgebra

universe u

set_option linter.unusedSectionVars false

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts

variable {O' : Type u} [CommRing O'] [IsDomain O'] {n k : ℕ} (nr : Fin k → (Fin n → ℤ) →+ ℤ) {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) (s : ℕ) {ϖ : O'}

abbrev ToricQuotient (ϖ : O') : Type u := AddMonoidAlgebra O' (monomialCone nr) ⧸ toricIdeal nr hq ϖ

theorem eq_zero_of_mul_algebraMap_eq_zero (hϖ : ϖ ≠ 0) (x : ToricQuotient nr hq ϖ) (hx : x * algebraMap O' (ToricQuotient nr hq ϖ) ϖ = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mem_span_of_smul_mem _ hϖ f hx)

theorem algebraMap_mem_nonZeroDivisors_toricModel (hϖ : ϖ ≠ 0) :
    algebraMap O' (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) ϖ ∈
      nonZeroDivisors (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro p hp
  ext m
  have := congrArg (fun p => MvPolynomial.coeff m p) hp
  simp only [MvPolynomial.algebraMap_apply, mul_comm p, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply] at this
  rw [MvPolynomial.coeff_zero_apply]
  exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.eq_zero_of_mul_algebraMap_eq_zero nr hq hϖ _ (by rw [mul_comm]; exact this)

theorem isReduced_quotient_span_algebraMap_of_prime (hϖ : Prime ϖ) :
    IsReduced (ToricQuotient nr hq ϖ ⧸ Ideal.span {algebraMap O' (ToricQuotient nr hq ϖ) ϖ}) := by
  have h := isRadical_toricIdeal_sup nr hq hϖ
  rw [Ideal.isRadical_iff_quotient_reduced] at h
  have e : Ideal.span {algebraMap O' (ToricQuotient nr hq ϖ) ϖ} =
      (Ideal.span {algebraMap O' (AddMonoidAlgebra O' (monomialCone nr)) ϖ}).map
        (Ideal.Quotient.mk (toricIdeal nr hq ϖ)) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.Quotient.mk_algebraMap]
  rw [e]
  exact isReduced_of_injective (DoubleQuot.quotQuotEquivQuotSup _ _).toRingHom
    (DoubleQuot.quotQuotEquivQuotSup _ _).injective

theorem isReduced_toricModel_quotient_span_algebraMap (hϖ : Prime ϖ) :
    IsReduced (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ ⧸
      Ideal.span {algebraMap O' (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) ϖ}) := by
  have := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.isReduced_quotient_span_algebraMap_of_prime nr hq hϖ
  have e : Ideal.span {algebraMap O' (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) ϖ} =
      Ideal.map (MvPolynomial.C (σ := Fin s)) (Ideal.span {algebraMap O' (ToricQuotient nr hq ϖ) ϖ}) := by
    rw [Ideal.map_span, Set.image_singleton, MvPolynomial.algebraMap_apply]
  rw [e]
  let f := (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin s)
    (Ideal.span {algebraMap O' (ToricQuotient nr hq ϖ) ϖ})).symm
  exact isReduced_of_injective f.toRingEquiv.toRingHom f.injective

theorem exists_algebraMap_eq_of_isIntegral_toricModel (hϖ : Prime ϖ)
    (z : Localization.Away (algebraMap O' (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) ϖ))
    (hz : IsIntegral (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) z) :
    ∃ t, algebraMap (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) _ t = z :=
  exists_of_isIntegral_away _ (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.algebraMap_mem_nonZeroDivisors_toricModel nr hq s hϖ.ne_zero) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.isReduced_toricModel_quotient_span_algebraMap nr hq s hϖ) z hz

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts
