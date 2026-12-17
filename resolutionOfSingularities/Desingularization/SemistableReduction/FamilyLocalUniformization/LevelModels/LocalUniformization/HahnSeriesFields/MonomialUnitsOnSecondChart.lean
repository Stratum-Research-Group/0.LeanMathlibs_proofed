import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.RestrictionOfPointOnSecondChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.MovesBoundaryByUnits
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartMonomialUnits
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem zpow_mem_subalgebra {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω} (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) {w : Ω} (hw : w ∈ E.S) (hw1 : ‖w‖ = 1) (m : ℤ) :
    w ^ m ∈ E.S := by
  rcases m with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem hw n
  · rw [zpow_negSucc]
    exact E.inv _ (pow_mem hw _) (by rw [norm_pow, hw1, one_pow])

theorem exists_monomial_unit_of_boundaryCoord_secondChart (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g) (i : Fin X.C₂.r) :
    ∃ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (γ : k) (e : Ω) (m : Fin Z.R₁.r → ℤ) (ε : Ω), (f : Ω) = X.C₂.x i ∧ γ ≠ 0 ∧ e ∈ Z.R₁.R ∧
      ‖e‖ = 1 ∧ Z.Qb f = algebraMap k Ω γ * e * ∏ j, Z.R₁.x j ^ m j ∧ ε ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) ∧
      ‖ε‖ = 1 ∧ g.symm (Z.Qb f) = Z.Qb f * ε := by
  have hx2R : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
  have hx3 : X.C₂.x i ∈ X.C₃.R := (X.h₃ true).le.1.1 hx2R
  have hm3 : X.C₃.IsMonomial (X.C₂.x i) := (X.h₃ true).le.2 i
  have hK : X.C₂.x i ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₂ hx2R
  let f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨_, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.base_le_adjoinParams_gaussVar Z hK⟩
  obtain ⟨γ, hγ, e, he, he1, m, hem⟩ := (Z.above f hx3).2.2 hm3
  have he1' : ‖e‖ = 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients.normValuation_eq_one_iff.1 he1
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he1'; exact zero_ne_one he1'
  choose w hwS hw1 hwx using Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.movesBoundaryByUnits_symm_of_isCompatibleIsometry hg E
  have heS : e ∈ E.S := E.adjoin_le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing Z.R₁ a he)
  have hgeS : g.symm e ∈ E.S := E.gS' _ heS
  have hge1 : ‖g.symm e‖ = 1 := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_symm_apply_of_isCompatibleIsometry hg]; exact he1'
  refine ⟨f, γ, e, m, g.symm e * e⁻¹ * ∏ j, w j ^ m j, rfl, hγ, he, he1', hem, ?_, ?_, ?_⟩
  · have hS : g.symm e * e⁻¹ * ∏ j, w j ^ m j ∈ E.S :=
      mul_mem (mul_mem hgeS (E.inv _ heS he1')) (prod_mem fun j _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartMonomialUnits.zpow_mem_subalgebra E (hwS j) (hw1 j) (m j))
    have := E.hS
    rw [← this]
    exact hS
  · rw [norm_mul, norm_mul, norm_inv, hge1, he1', norm_prod]
    simp [norm_zpow, hw1]
  · have h1 : g.symm (Z.Qb f) = algebraMap k Ω γ * g.symm e * ∏ j, (Z.R₁.x j * w j) ^ m j := by
      rw [hem, map_mul, map_mul, AlgEquiv.commutes, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_zpow₀, hwx j]
    rw [h1, hem]
    simp only [mul_zpow, Finset.prod_mul_distrib]
    field_simp

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartMonomialUnits
