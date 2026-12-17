import Desingularization.SemistableReduction.StableCharts.CloseExtensionOfLocalMonomialization
import Desingularization.SemistableReduction.StableCharts.LocalizationAtCenterValuation
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem productChartRing_secondChart_le_localHenselization (X : ChartTowerData p K a FF ℓA) {S : Subalgebra k Ω} (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) :
    productChartRing X.C₂ a ≤ S := by
  intro z hz
  rw [← SetLike.mem_coe, hS]
  exact LocalHenselizationToricRefinement.mem_localHenselization_of_mem hz

theorem productChartRing_firstChart_le_localHenselization (X : ChartTowerData p K a FF ℓA) {S : Subalgebra k Ω} (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) :
    productChartRing X.C₁ a ≤ S :=
  productChartRing_firstChart_le_secondChart.trans (productChartRing_secondChart_le_localHenselization X hS)

theorem norm_le_one_of_mem_localHenselization (hB : LargeField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTowerData p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (f : S) : ‖(f : Ω)‖ ≤ 1 := by
  have hB1 : ∀ g ∈ productChartRing X.C₂ a, normValuation Ω g ≤ 1 := fun g hg => by
    rw [normValuation_apply]; exact_mod_cast norm_le_one_of_mem_productChartRing hB ha X.C₂ g hg
  have hf : (f : Ω) ∈ localHenselization (normValuation Ω) (productChartRing X.C₂ a) := by rw [← hS]; exact f.2
  obtain ⟨f₁, hf₁, hff⟩ := LocalizationAtCenterValuation.exists_mem_localizationAtCenter_valuation_sub_lt_one hB1 hf
  have h1 := LocalizationAtCenterValuation.valuation_le_one_of_mem_localizationAtCenter hB1 hf₁
  have hle : normValuation Ω (f : Ω) ≤ 1 := by
    have e : (f : Ω) = (f - f₁) + f₁ := by ring
    rw [e]; exact le_trans ((normValuation Ω).map_add _ _) (max_le hff.le h1)
  rw [normValuation_apply] at hle; exact_mod_cast hle

theorem isCentredPoint_localHenselization_val (hB : LargeField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTowerData p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) : IsCentredPoint S X.C₂.x S.val :=
  ⟨fun f => ⟨norm_le_one_of_mem_localHenselization hB ha X hS f, id⟩, fun i f hf => by simp [hf]⟩

theorem isCentredPoint_isometry_comp {B : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : B →ₐ[k] Ω} (hπ : IsCentredPoint B x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ w, ‖j w‖ = ‖w‖) : IsCentredPoint B x ((j : Ω →ₐ[k] Ω).comp π) :=
  ⟨fun f => by simpa [hj] using hπ.1 f, fun i f hf => by simpa [hj] using hπ.2 i f hf⟩

theorem familyMove_val_eq_toAlgEquiv_comp (hB : LargeField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTowerData p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (b : Bool) (t : Fin n) :
    X.mφ b t (S.val.comp (Subalgebra.inclusion (productChartRing_firstChart_le_localHenselization X hS))) =
      ((((if b then (FF t).g else (FF t).g.symm) : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val).comp
        (Subalgebra.inclusion (productChartRing_firstChart_le_adjoinTuple X)) := by
  have hmeq := X.mφ_eq S (productChartRing_firstChart_le_localHenselization X hS) hS S.val (isCentredPoint_localHenselization_val hB ha X hS) b t
  apply productChartRing_algHom_ext X
  · intro f hf
    have hmem : (if b then (FF t).g else (FF t).g.symm) f ∈ S := by
      rw [← SetLike.mem_coe, hS]
      cases b
      · exact (X.g_mem t f hf).2
      · exact (X.g_mem t f hf).1
    rw [hmeq ⟨f, firstChart_le_productChartRing X hf⟩ ⟨_, hmem⟩ rfl]
    rfl
  · intro i
    have hmem : a i ∈ S := productChartRing_firstChart_le_localHenselization X hS (tuple_mem_productChartRing X.C₁ i)
    rw [hmeq ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ ⟨a i, hmem⟩ (TowerOverChart.WordEvaluation.toAlgEquiv_or_symm_apply_tuple (FF t) b i).symm]
    show a i = (if b then (FF t).g else (FF t).g.symm) (a i)
    exact (TowerOverChart.WordEvaluation.toAlgEquiv_or_symm_apply_tuple (FF t) b i).symm

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
