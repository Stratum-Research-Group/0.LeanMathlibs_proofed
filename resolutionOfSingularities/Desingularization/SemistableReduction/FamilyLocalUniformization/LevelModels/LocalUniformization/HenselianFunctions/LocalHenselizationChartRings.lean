import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CloseIsometricExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NearCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem productChartRing_secondChart_le_localHenselization (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a ≤ S := fun z hz => by rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hz

theorem productChartRing_firstChart_le_localHenselization (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a ≤ S := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_secondChart_le_localHenselization X hS)

theorem norm_le_one_of_mem_localHenselization (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (f : S) : ‖(f : Ω)‖ ≤ 1 := by
  have hB1 : ∀ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω g ≤ 1 := fun g hg => by
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply]; exact_mod_cast Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.norm_le_one_of_mem_productChartRing hB ha X.C₂ g hg
  have hf : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) := by rw [← hS]; exact f.2
  obtain ⟨f₁, hf₁, hff⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.NearCenterSubalgebra.exists_mem_localizationAtCenter_sub_lt_one hB1 hf
  have h1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.NearCenterSubalgebra.le_one_of_mem_localizationAtCenter hB1 hf₁
  have : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (f : Ω) ≤ 1 := by
    have e : (f : Ω) = (f - f₁) + f₁ := by ring
    rw [e]; exact le_trans ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).map_add _ _) (max_le hff.le h1)
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] at this; exact_mod_cast this

theorem isCentredPoint_val_localHenselization (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S X.C₂.x S.val :=
  ⟨fun f => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.norm_le_one_of_mem_localHenselization hB ha X hS f, id⟩, fun i f hf => by simp [hf]⟩

theorem isCentredPoint_isometry_comp {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} {π : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω} (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint B x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ w, ‖j w‖ = ‖w‖) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint B x (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp π) :=
  ⟨fun f => by simpa [hj] using hπ.1 f, fun i f hf => by simpa [hj] using hπ.2 i f hf⟩

theorem familyMove_val_eq_aut (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (b : Bool) (t : Fin n) :
    X.mφ b t (S.val.comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_firstChart_le_localHenselization X hS))) =
      (((((if b then (FF t).g else (FF t).g.symm) : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).val).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp
        (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_firstChart_le_adjoinParams X)) := by
  have hmeq := X.mφ_eq S (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_firstChart_le_localHenselization X hS) hS S.val (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.isCentredPoint_val_localHenselization hB ha X hS) b t
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_algHom_ext X
  · intro f hf
    have hmem : (if b then (FF t).g else (FF t).g.symm) f ∈ S := by
      rw [← SetLike.mem_coe, hS]
      cases b
      · exact (X.g_mem t f hf).2
      · exact (X.g_mem t f hf).1
    rw [hmeq ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf⟩ ⟨_, hmem⟩ rfl]
    rfl
  · intro i
    have hmem : a i ∈ S := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_firstChart_le_localHenselization X hS (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i)
    rw [hmeq ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ ⟨a i, hmem⟩ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions.familyMap_apply_param (FF t) b i).symm]
    show a i = (if b then (FF t).g else (FF t).g.symm) (a i)
    exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions.familyMap_apply_param (FF t) b i).symm

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
