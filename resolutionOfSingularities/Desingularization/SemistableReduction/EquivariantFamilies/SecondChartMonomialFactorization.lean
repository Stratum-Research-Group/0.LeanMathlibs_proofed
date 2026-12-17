import Desingularization.SemistableReduction.EquivariantFamilies.SecondChartAgreement
import Desingularization.SemistableReduction.StableCharts.CompatibleAutomorphisms
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.EquivariantActions.SecondChartFactorization
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms Desingularization.SemistableReduction.FormalFlows.LawPowerSeries

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem zpow_mem_subalgebra_of_norm_eq_one {Z : LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω} (E : StableHenselization Z g) {w : Ω} (hw : w ∈ E.S) (hw1 : ‖w‖ = 1) (m : ℤ) :
    w ^ m ∈ E.S := by
  rcases m with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem hw n
  · rw [zpow_negSucc]
    exact E.inv _ (pow_mem hw _) (by rw [norm_pow, hw1, one_pow])

theorem exists_monomial_factorization_secondChart (Z : LaterGaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAut Z g) (E : StableHenselization Z g) (i : Fin X.C₂.r) :
    ∃ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (e : Ω) (m : Fin Z.R₁.r → ℤ) (ε : Ω), (f : Ω) = X.C₂.x i ∧ e ∈ Z.R₁.R ∧
      ‖e‖ = 1 ∧ Z.Qb f = e * ∏ j, Z.R₁.x j ^ m j ∧ ε ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ (Fin.append a Y.c)) ∧
      ‖ε‖ = 1 ∧ g.symm (Z.Qb f) = Z.Qb f * ε := by
  have hx2R : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
  have hx3 : X.C₂.x i ∈ X.C₃.R := (X.h₃ true).le.1.1 hx2R
  have hm3 : X.C₃.IsMonomial (X.C₂.x i) := (X.h₃ true).le.2 i
  have hK : X.C₂.x i ∈ K := MonomialElements.mem_of_mem_localRing X.C₂ hx2R
  let f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨_, LocalHenselizationBoundary.base_le_adjoinTuple_gaussVariables Z hK⟩
  obtain ⟨e, he, he1, m, hem⟩ := (Z.above f hx3).2.2 hm3
  have he1' : ‖e‖ = 1 := normValuation_eq_one_iff.1 he1
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he1'; exact zero_ne_one he1'
  choose w hwS hw1 hwx using movesBoundaryByUnits_symm_of_isCompatibleAut hg E
  have heS : e ∈ E.S := E.baseRing_le (MonomialElements.localRing_le_productChartRing Z.R₁ a he)
  have hgeS : g.symm e ∈ E.S := E.gS' _ heS
  have hge1 : ‖g.symm e‖ = 1 := by rw [norm_symm_apply_of_isCompatibleAut hg]; exact he1'
  refine ⟨f, e, m, g.symm e * e⁻¹ * ∏ j, w j ^ m j, rfl, he, he1', hem, ?_, ?_, ?_⟩
  · have hS : g.symm e * e⁻¹ * ∏ j, w j ^ m j ∈ E.S :=
      mul_mem (mul_mem hgeS (E.inv _ heS he1')) (prod_mem fun j _ => zpow_mem_subalgebra_of_norm_eq_one E (hwS j) (hw1 j) (m j))
    have := E.hS
    rw [← this]
    exact hS
  · rw [norm_mul, norm_mul, norm_inv, hge1, he1', norm_prod]
    simp [norm_zpow, hw1]
  · have h1 : g.symm (Z.Qb f) = g.symm e * ∏ j, (Z.R₁.x j * w j) ^ m j := by
      rw [hem, map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_zpow₀, hwx j]
    rw [h1, hem]
    simp only [mul_zpow, Finset.prod_mul_distrib]
    field_simp

end
end Desingularization.SemistableReduction.EquivariantActions.SecondChartFactorization
