import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.LocalizationAtCenter
open Polynomial IsLocalRing
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter

theorem exists_map_eq_C_mul_residueField {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] (m : p.ResidueField[X]) :
    ∃ (P : R[X]) (b : p.ResidueField), b ≠ 0 ∧ P.map (algebraMap R p.ResidueField) = C b * m := by
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (R ⧸ p)) m
  obtain ⟨P, hP⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    (IsLocalization.integerNormalization (nonZeroDivisors (R ⧸ p)) m)
  refine ⟨P, algebraMap (R ⧸ p) p.ResidueField b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbM, ?_⟩
  rw [IsScalarTower.algebraMap_eq R (R ⧸ p) p.ResidueField, ← Polynomial.map_map]
  have e : algebraMap R (R ⧸ p) = Ideal.Quotient.mk p := rfl
  rw [e, hP, hb, Algebra.smul_def, Polynomial.algebraMap_apply]

variable {O : Type*} [CommRing O] {Ω : Type u} [Field Ω] [Algebra O Ω] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 1600000 in
theorem exists_separable_polynomial_of_isUnramifiedAt {R : Type*} [CommRing R] (A : Subalgebra O Ω) (hA : ∀ f ∈ A, w f ≤ 1)
    [Algebra R A] [Algebra.FiniteType R A] (ρ : R →+* Ω)
    (hρ : ∀ a, ((algebraMap R A a : A) : Ω) = ρ a)
    (hU : Algebra.IsUnramifiedAt R (centerIdeal A hA)) :
    ∀ g ∈ localizationAtCenter w A, ∃ P : R[X], w ((P.map ρ).eval g) < 1 ∧ w ((derivative (P.map ρ)).eval g) = 1 := by
  intro g hg
  set q := centerIdeal A hA
  set p := q.under R
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have hsep := ((Algebra.isUnramifiedAt_iff_map_eq R p q).1 hU).1
  obtain ⟨y, rfl⟩ := exists_liftLocalizationAtCenter_eq (hA := hA) hg
  set z : q.ResidueField := residue (Localization.AtPrime q) y
  have hz : IsSeparable p.ResidueField z := Algebra.IsSeparable.isSeparable _ z
  obtain ⟨P, b, hb0, hP⟩ := exists_map_eq_C_mul_residueField p (minpoly p.ResidueField z)
  have hcomm : (residue (Localization.AtPrime q)).comp (algebraMap R (Localization.AtPrime q)) =
      (algebraMap p.ResidueField q.ResidueField).comp (algebraMap R p.ResidueField) := by
    ext r
    simp only [RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime p) p.ResidueField,
      IsScalarTower.algebraMap_apply R (Localization.AtPrime p) (Localization.AtPrime q)]
    rfl
  have hφ : (liftLocalizationAtCenter A hA).comp (algebraMap R (Localization.AtPrime q)) = ρ := by
    ext r
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R A (Localization.AtPrime q), liftLocalizationAtCenter_algebraMap, hρ]
  have hres : ∀ H : R[X], residue (Localization.AtPrime q) ((H.map (algebraMap R (Localization.AtPrime q))).eval y) =
      aeval z (H.map (algebraMap R p.ResidueField)) := by
    intro H
    rw [eval_map, hom_eval₂, hcomm, aeval_def, eval₂_map]
  have hval : ∀ H : R[X], liftLocalizationAtCenter A hA ((H.map (algebraMap R (Localization.AtPrime q))).eval y) = (H.map ρ).eval (liftLocalizationAtCenter A hA y) := by
    intro H
    rw [eval_map, hom_eval₂, hφ, eval_map]
  have h0 : aeval z (P.map (algebraMap R p.ResidueField)) = 0 := by
    rw [hP, map_mul, minpoly.aeval, mul_zero]
  have h1 : aeval z ((derivative P).map (algebraMap R p.ResidueField)) ≠ 0 := by
    rw [← derivative_map, hP, derivative_mul, derivative_C, zero_mul, zero_add, map_mul, aeval_C]
    exact mul_ne_zero ((algebraMap p.ResidueField q.ResidueField).injective.ne_iff.2 hb0 |>.trans_eq (map_zero _) |> fun h => h)
      (hz.aeval_derivative_ne_zero (minpoly.aeval _ _))
  refine ⟨P, ?_, ?_⟩
  · rw [← hval, ← mem_maximalIdeal_iff_liftLocalizationAtCenter_lt_one, ← residue_eq_zero_iff, hres]; exact h0
  · rw [derivative_map, ← hval]
    refine le_antisymm (valuation_le_one_of_mem_localizationAtCenter hA _ (liftLocalizationAtCenter_mem_localizationAtCenter _)) (not_lt.1 fun hlt => h1 ?_)
    rw [← hres]; exact (residue_eq_zero_iff _).2 ((mem_maximalIdeal_iff_liftLocalizationAtCenter_lt_one _).2 hlt)

end Desingularization.SemistableReduction.LevelSubrings
