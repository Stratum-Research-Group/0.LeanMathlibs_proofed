import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.UniquePointOfGaussTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AlgHomExtensionOfQuotients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

def FamilyPreservesGaussNorm (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Prop := ∀ (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω), (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) →
  ∀ π, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π → ∀ (q : MvPolynomial (Fin N) K), (∀ d, ((q.coeff d : K) : Ω) ∈ X.C₁.R) → ∀ f' : S,
    (f' : Ω) = (FF t).g (eval₂ (K.val : K →+* Ω) a q) → ‖π f'‖ = ‖eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q‖

abbrev chartRingAdjoin (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω := X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a)

theorem param_mem_productChartRing (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (i : Fin N) : a i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a :=
  ⟨a i, (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩), 1, Subalgebra.one_mem _,
    by simp, by simp⟩

theorem aut_mem_of_mem_chartRingAdjoin (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) :
    ∀ z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, (FF t).g z ∈ S := by
  have hRS : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a, z ∈ S := fun z hz => by rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hz
  have h1 : X.C₁.R ≤ S.comap (((FF t).g : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) := fun z hz => by
    show (FF t).g z ∈ S
    rw [← SetLike.mem_coe, hS]; exact (X.g_mem t z hz).1
  have h2 : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ S.comap (((FF t).g : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    show (FF t).g (a i) ∈ S
    rw [(FF t).map_param i]; exact hRS _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.param_mem_productChartRing X i)
  exact fun z hz => sup_le h1 h2 hz

noncomputable def pointCompFamily (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω :=
  π.comp (((((FF t).g : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X).val).codRestrict S fun z => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS z z.2)

theorem pointCompFamily_apply (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (z : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily X t S hS π z = π ⟨(FF t).g z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.aut_mem_of_mem_chartRingAdjoin X t S hS z z.2⟩ := rfl

theorem exists_eq_div_of_mem_adjoinParams (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) :
    ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a, ∃ y ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, ∃ z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, z ≠ 0 ∧ x = y / z := by
  classical
  let F' : IntermediateField k Ω :=
    { carrier := {x | ∃ y ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, ∃ z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, z ≠ 0 ∧ x = y / z}
      mul_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * y', mul_mem hy hy', z * z', mul_mem hz hz', mul_ne_zero hz0 hz0', by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * z' + z * y', add_mem (mul_mem hy hz') (mul_mem hz hy'), z * z', mul_mem hz hz',
          mul_ne_zero hz0 hz0', by rw [div_add_div _ _ hz0 hz0']⟩
      zero_mem' := ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => by
        by_cases hc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω c) ≤ 1
        · exact ⟨algebraMap k Ω c, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X).algebraMap_mem (⟨c, hc⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)), 1, one_mem _, one_ne_zero, by simp⟩
        · have hc' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω c⁻¹) ≤ 1 := by
            rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le
          have hc0 : algebraMap k Ω c⁻¹ ≠ 0 := by
            intro h0; apply hc; rw [map_inv₀, inv_eq_zero] at h0; rw [h0, map_zero]; exact zero_le_one
          exact ⟨1, one_mem _, algebraMap k Ω c⁻¹, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X).algebraMap_mem (⟨c⁻¹, hc'⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)), hc0, by
            rw [map_inv₀, one_div, inv_inv]⟩
      inv_mem' := by
        rintro _ ⟨y, hy, z, hz, hz0, rfl⟩
        by_cases hy0 : y = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hy0]⟩
        · exact ⟨z, hz, y, hy, hy0, by rw [inv_div]⟩ }
  have hK : K ≤ F' := by
    intro x hx
    obtain ⟨B, hB, hR⟩ := X.C₁.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
    have hBR : ∀ y ∈ B, y ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X := fun y hy => (le_sup_left : X.C₁.R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X) (by
      rw [← SetLike.mem_coe, hR]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩)
    by_cases h0 : h = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
    · exact ⟨g, hBR g hg, h, hBR h hh, h0, rfl⟩
  have ha : adjoin k (range a) ≤ F' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X) (Algebra.subset_adjoin ⟨i, rfl⟩), 1, one_mem _,
      one_ne_zero, by simp⟩
  intro x hx
  exact sup_le hK ha hx

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
