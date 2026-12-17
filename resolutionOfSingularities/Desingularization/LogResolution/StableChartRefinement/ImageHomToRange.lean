import Desingularization.LogResolution.StableChartRefinement.ImageOnEmptyAdjoinToRange
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def imageHomToRange (Y : PushedValuation X) : K →ₐ[k] Y.Q.fieldRange :=
  (imageOnBase Y).codRestrict Y.Q.fieldRange.toSubalgebra (fun _ => AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)

theorem lt_sq_of_lt_pow_four_of_le {θ e₁ J : ℝ≥0} (hθ : θ < e₁ ^ 4) (he : e₁ ≤ J) (hJ1 : J ≤ 1) : θ < J ^ 2 := by
  have he1 : e₁ ≤ 1 := he.trans hJ1
  calc θ < e₁ ^ 4 := hθ
    _ ≤ e₁ ^ 2 := pow_le_pow_of_le_one (by positivity) he1 (by norm_num)
    _ ≤ J ^ 2 := pow_le_pow_left₀ (by positivity) he 2

theorem pos_of_lt_pow_four {θ e₁ : ℝ≥0} (hθ : θ < e₁ ^ 4) : 0 < e₁ := by
  have h : e₁ ≠ 0 := by rintro rfl; simp at hθ
  exact pos_iff_ne_zero.2 h

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
