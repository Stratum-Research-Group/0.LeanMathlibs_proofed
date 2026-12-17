import Desingularization.LogResolution.StableChartRefinement.InversePoint
import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfVariables
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

noncomputable def laurentMonomial (Z : GaussExtension Y) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ) : Ω :=
  (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l

theorem nnnorm_variables (Z : GaussExtension Y) (l : Fin (Z.m + 1)) : ‖allGaussVars Z l‖₊ = (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) l :=
  (isGaussTuple_variables Z).1 l

theorem variables_ne_zero (Z : GaussExtension Y) (l : Fin (Z.m + 1)) : allGaussVars Z l ≠ 0 := by
  intro h
  have h1 := nnnorm_variables Z l
  rw [h, nnnorm_zero] at h1
  revert h1
  refine Fin.cases ?_ (fun j => ?_) l
  · simp only [Fin.cons_zero]; exact fun h => (ne_of_lt Y.ru_pos) h
  · simp only [Fin.cons_succ]; exact fun h => (ne_of_lt (Z.r_mem j).1) h

theorem secondChart_monomialCoords_ne_zero (j : Fin X.C₂.r) : X.C₂.x j ≠ 0 := X.C₂.valIndep.1 j

theorem laurentMonomial_mul (Z : GaussExtension Y) (α α' : Fin X.C₂.r → ℤ) (β β' : Fin (Z.m + 1) → ℤ) :
    laurentMonomial Z α β * laurentMonomial Z α' β' = laurentMonomial Z (α + α') (β + β') := by
  have h1 : ∏ j, X.C₂.x j ^ (α + α') j = (∏ j, X.C₂.x j ^ α j) * ∏ j, X.C₂.x j ^ α' j := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun j _ => zpow_add₀ (secondChart_monomialCoords_ne_zero j) _ _)
  have h2 : ∏ l, allGaussVars Z l ^ (β + β') l = (∏ l, allGaussVars Z l ^ β l) * ∏ l, allGaussVars Z l ^ β' l := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun l _ => zpow_add₀ (variables_ne_zero Z l) _ _)
  simp only [laurentMonomial]; rw [h1, h2]; ring

theorem laurentMonomial_zero_zero (Z : GaussExtension Y) : laurentMonomial Z 0 0 = 1 := by simp [laurentMonomial]

theorem nnnorm_prod_zpow_monomialCoords (α : Fin X.C₂.r → ℤ) : ‖∏ j, X.C₂.x j ^ α j‖₊ = ∏ j, normValuation Ω (X.C₂.x j) ^ α j := by
  rw [nnnorm_prod]; simp_rw [nnnorm_zpow]; rfl

theorem laurentMonomial_exponent_eq_of_norm_eq_one (Z : GaussExtension Y) {α α' : Fin X.C₂.r → ℤ} {β : Fin (Z.m + 1) → ℤ}
    (h : ‖laurentMonomial Z α β‖ = 1) (h' : ‖laurentMonomial Z α' β‖ = 1) : α = α' := by
  have hv : ‖∏ l, allGaussVars Z l ^ β l‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (variables_ne_zero Z l))
  simp only [laurentMonomial, norm_mul] at h h'
  have e : ‖∏ j, X.C₂.x j ^ α j‖ = ‖∏ j, X.C₂.x j ^ α' j‖ :=
    mul_right_cancel₀ hv (h.trans h'.symm)
  have e' : ‖∏ j, X.C₂.x j ^ α j‖₊ = ‖∏ j, X.C₂.x j ^ α' j‖₊ := NNReal.eq (by simpa using e)
  rw [nnnorm_prod_zpow_monomialCoords, nnnorm_prod_zpow_monomialCoords] at e'
  have hx0 : ∀ j, normValuation Ω (X.C₂.x j) ≠ 0 := fun j => by
    rw [normValuation_eq_nnnorm]; exact nnnorm_ne_zero_iff.2 (secondChart_monomialCoords_ne_zero j)
  have key : ∏ j, normValuation Ω (X.C₂.x j) ^ (α - α') j = 1 := by
    simp_rw [Pi.sub_apply, zpow_sub₀ (hx0 _), div_eq_mul_inv, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, e']
    exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 (fun j _ => zpow_ne_zero _ (hx0 j)))
  exact sub_eq_zero.1 (X.C₂.valIndep.2 _ key)

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
