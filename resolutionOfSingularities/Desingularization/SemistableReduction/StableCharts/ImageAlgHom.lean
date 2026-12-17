import Desingularization.SemistableReduction.StableCharts.RestrictAdjoinEmptyOntoRange
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

noncomputable def imageAlgHom (Y : PushedEmbedding X) : K →ₐ[k] Y.Q.fieldRange :=
  (restrictQ Y).codRestrict Y.Q.fieldRange.toSubalgebra (fun _ => AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)

theorem lt_sq_of_lt_pow_four {θ e₁ J : ℝ≥0} (hθ : θ < e₁ ^ 4) (he : e₁ ≤ J) (hJ1 : J ≤ 1) : θ < J ^ 2 := by
  have he1 : e₁ ≤ 1 := he.trans hJ1
  have h42 : e₁ ^ 4 ≤ e₁ ^ 2 := pow_le_pow_of_le_one (by positivity) he1 (by norm_num)
  have h2J : e₁ ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ (by positivity) he 2
  exact lt_of_lt_of_le hθ (h42.trans h2J)

theorem pos_of_lt_pow_four {θ e₁ : ℝ≥0} (hθ : θ < e₁ ^ 4) : 0 < e₁ := by
  have h : e₁ ≠ 0 := by
    rintro rfl
    simp at hθ
  exact pos_iff_ne_zero.2 h

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
