import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FullIn
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleVariables
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

noncomputable def laurentMonomial (Z : LaterGaussExtension Y) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ) : Ω :=
  (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l

theorem nnnorm_variables (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : ‖allVars Z l‖₊ = (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) l :=
  (isGaussTuple_variables Z).1 l

theorem variables_ne_zero (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : allVars Z l ≠ 0 := by
  intro h
  have h1 := nnnorm_variables Z l
  rw [h, nnnorm_zero] at h1
  revert h1
  refine Fin.cases ?_ (fun j => ?_) l
  · simp only [Fin.cons_zero]; exact fun h => (ne_of_lt Y.ru_pos) h
  · simp only [Fin.cons_succ]; exact fun h => (ne_of_lt (Z.r_mem j).1) h

theorem secondChart_boundaryCoord_ne_zero (j : Fin X.C₂.r) : X.C₂.x j ≠ 0 := X.C₂.valIndep.1 j

theorem laurentMonomial_mul (Z : LaterGaussExtension Y) (α α' : Fin X.C₂.r → ℤ) (β β' : Fin (Z.m + 1) → ℤ) :
    laurentMonomial Z α β * laurentMonomial Z α' β' = laurentMonomial Z (α + α') (β + β') := by
  have h1 : ∏ j, X.C₂.x j ^ (α + α') j = (∏ j, X.C₂.x j ^ α j) * ∏ j, X.C₂.x j ^ α' j := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun j _ => zpow_add₀ (secondChart_boundaryCoord_ne_zero j) _ _)
  have h2 : ∏ l, allVars Z l ^ (β + β') l = (∏ l, allVars Z l ^ β l) * ∏ l, allVars Z l ^ β' l := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun l _ => zpow_add₀ (variables_ne_zero Z l) _ _)
  simp only [laurentMonomial]; rw [h1, h2]; ring

theorem laurentMonomial_zero (Z : LaterGaussExtension Y) : laurentMonomial Z 0 0 = 1 := by simp [laurentMonomial]

theorem nnnorm_prod_boundaryCoord_zpow (α : Fin X.C₂.r → ℤ) : ‖∏ j, X.C₂.x j ^ α j‖₊ = ∏ j, normValuation Ω (X.C₂.x j) ^ α j := by
  rw [nnnorm_prod]; simp_rw [nnnorm_zpow]; rfl

theorem exponent_eq_of_norm_laurentMonomial_eq_one (Z : LaterGaussExtension Y) {γ γ' : k} (hγ : γ ≠ 0) (hγ' : γ' ≠ 0) {α α' : Fin X.C₂.r → ℤ} {β : Fin (Z.m + 1) → ℤ}
    (h : ‖algebraMap k Ω γ * laurentMonomial Z α β‖ = 1) (h' : ‖algebraMap k Ω γ' * laurentMonomial Z α' β‖ = 1) :
    α = α' ∧ ‖algebraMap k Ω γ‖ = ‖algebraMap k Ω γ'‖ := by
  have hv : ‖∏ l, allVars Z l ^ β l‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (variables_ne_zero Z l))
  simp only [laurentMonomial, norm_mul] at h h'
  have e : ‖algebraMap k Ω γ‖ * ‖∏ j, X.C₂.x j ^ α j‖ = ‖algebraMap k Ω γ'‖ * ‖∏ j, X.C₂.x j ^ α' j‖ := by
    have := h.trans h'.symm
    rw [← mul_assoc, ← mul_assoc] at this
    exact mul_right_cancel₀ hv this
  have e' : ‖algebraMap k Ω γ‖₊ * ‖∏ j, X.C₂.x j ^ α j‖₊ = ‖algebraMap k Ω γ'‖₊ * ‖∏ j, X.C₂.x j ^ α' j‖₊ :=
    NNReal.eq (by simpa using e)
  rw [nnnorm_prod_boundaryCoord_zpow, nnnorm_prod_boundaryCoord_zpow] at e'
  have hx0 : ∀ j, normValuation Ω (X.C₂.x j) ≠ 0 := fun j => by
    rw [normValuation_apply]; exact nnnorm_ne_zero_iff.2 (secondChart_boundaryCoord_ne_zero j)
  have hP0 : ∀ α : Fin X.C₂.r → ℤ, ∏ j, normValuation Ω (X.C₂.x j) ^ α j ≠ 0 :=
    fun α => Finset.prod_ne_zero_iff.2 (fun j _ => zpow_ne_zero _ (hx0 j))
  have hγ0 : ‖algebraMap k Ω γ‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 ((map_ne_zero _).2 hγ)
  have key : ∏ j, normValuation Ω (X.C₂.x j) ^ (α - α') j = (normValuation Ω).comap (algebraMap k Ω) (γ' / γ) := by
    simp only [Pi.sub_apply, zpow_sub₀ (hx0 _), Finset.prod_div_distrib]
    show _ = ‖algebraMap k Ω (γ' / γ)‖₊
    rw [map_div₀, nnnorm_div, div_eq_div_iff (hP0 α') hγ0, mul_comm]
    exact e'
  have hα : α = α' := sub_eq_zero.1 (X.C₂.valIndep.2 _ (γ' / γ) (div_ne_zero hγ' hγ) key)
  subst hα
  refine ⟨rfl, mul_right_cancel₀ ?_ e⟩
  rw [norm_ne_zero_iff]; exact Finset.prod_ne_zero_iff.2 (fun j _ => zpow_ne_zero _ (secondChart_boundaryCoord_ne_zero j))

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
