import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationHenselianFunction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EtaleNondegenerateSolutions
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace LocalHenselianPoints

section
variable {A : Type u} [CommRing A] {m : ℕ} (G : Fin m → MvPolynomial (Fin m) A)

abbrev presentationQuotient := MvPolynomial (Fin m) A ⧸ Ideal.span (Set.range G)
noncomputable abbrev jacobianDetQuotient : presentationQuotient G := Ideal.Quotient.mk _ (HenselSolutions.jacobianDet G)
abbrev localizationAwayJacobian := Localization.Away (jacobianDetQuotient G)

theorem algebraEtale_localizationAwayJacobian : Algebra.Etale A (localizationAwayJacobian G) := by
  let P : Algebra.PreSubmersivePresentation A (presentationQuotient G) (Fin m) (Fin m) :=
    .naive (v := G) id Function.injective_id
  have hP : P.jacobian = jacobianDetQuotient G := by
    rw [P.jacobian_eq_jacobiMatrix_det]
    have : P.jacobiMatrix = (Matrix.of fun i j => MvPolynomial.pderiv j (G i)).transpose := by
      ext i j : 1
      rw [P.jacobiMatrix_apply]; rfl
    rw [this, Matrix.det_transpose]
    simp only [Algebra.Generators.algebraMap_apply]
    have : (MvPolynomial.aeval P.val : MvPolynomial (Fin m) A →ₐ[A] presentationQuotient G) = Ideal.Quotient.mkₐ A _ := by
      ext i; simp; rfl
    exact DFunLike.congr_fun this _
  let Q : Algebra.PreSubmersivePresentation (presentationQuotient G) (localizationAwayJacobian G) Unit Unit := .localizationAway (localizationAwayJacobian G) (jacobianDetQuotient G)
  have hd : IsUnit (algebraMap (presentationQuotient G) (localizationAwayJacobian G) (jacobianDetQuotient G)) := IsLocalization.Away.algebraMap_isUnit _
  let S : Algebra.SubmersivePresentation A (localizationAwayJacobian G) (Unit ⊕ Fin m) (Unit ⊕ Fin m) :=
    { Q.comp P with
      jacobian_isUnit := by
        show IsUnit (Q.comp P).jacobian
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, hP,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
        exact hd.mul hd }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 A (localizationAwayJacobian G) :=
    S.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance
end

section
variable {k Ω : Type u} [CommSemiring k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def IsCloseToSubalgebra (R : Subalgebra k Ω) (t : Ω) : Prop := ‖t‖ ≤ 1 ∧ ∃ a ∈ R, ‖t - a‖ < 1

theorem isCloseToSubalgebra_div {R : Subalgebra k Ω} (hloc : ∀ f ∈ R, ‖f‖ = 1 → f⁻¹ ∈ R) {x y : Ω} (hx : IsCloseToSubalgebra R x)
    (hy : IsCloseToSubalgebra R y) (hy1 : ‖y‖ = 1) : IsCloseToSubalgebra R (x / y) := by
  obtain ⟨hx1, a, ha, hxa⟩ := hx
  obtain ⟨-, c, hc, hyc⟩ := hy
  have hc1 : ‖c‖ = 1 := by
    have := norm_eq_one_of_norm_sub_lt_one hy1 (by rw [norm_sub_rev]; exact hyc)
    exact this
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy1; exact zero_ne_one hy1
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; exact zero_ne_one hc1
  have ha1 : ‖a‖ ≤ 1 := norm_le_one_of_norm_sub_lt_one hx1 (by rw [norm_sub_rev]; exact hxa)
  refine ⟨by rw [norm_div, hy1, div_one]; exact hx1, a * c⁻¹, mul_mem ha (hloc c hc hc1), ?_⟩
  have e : x / y - a * c⁻¹ = ((x - a) * c + a * (c - y)) / (y * c) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, hy1, hc1, mul_one, div_one]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hc1, mul_one]; exact hxa
  · rw [norm_mul, norm_sub_rev]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha1) hyc

theorem norm_map_eq_one_of_isUnit {T : Type*} [CommRing T] (χ : T →+* Ω) (hχ : ∀ e, ‖χ e‖ ≤ 1) {u : T} (hu : IsUnit u) :
    ‖χ u‖ = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h := congrArg χ hv
  rw [map_mul, map_one] at h
  have h2 : ‖χ u‖ * ‖χ v‖ = 1 := by rw [← norm_mul, h, norm_one]
  refine le_antisymm (hχ u) ?_
  by_contra hc
  have hc' : ‖χ u‖ < 1 := lt_of_not_ge hc
  have : ‖χ u‖ * ‖χ v‖ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hχ v)) hc'
  rw [h2] at this
  exact lt_irrefl _ this
end

end LocalHenselianPoints
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
