import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ValueRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics.GenericPush.ValueRing
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem apply_mem_valueField_adjoinParams (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (j : Ω ≃ₐ[k] Ω)
    (hP1 : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a, P.1 f = j f) (hP2 : ∀ i, P.2 i = j (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i)) :
    ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ![Y.u]) Z.b, j f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z P := by
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ![Y.u]) Z.b ≤ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z P).comap (j : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.le_of_affineModel_subset Z fun g hg => ?_
      show j g ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z P
      rw [← hP1 ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.mem_firstChart_of_mem_affineModel Z hg)⟩]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_fst_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (a i) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z P
      rw [← hP1 ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_fst_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (![Y.u] i) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z P
      rw [Subsingleton.elim i 0, Matrix.cons_val_zero, ← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero Z, ← hP2]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_snd_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (Z.b i) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z P
      rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_succ Z, ← hP2]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_snd_mem_closure_valueRing Z P _
  exact fun f => hle f.2

theorem apply_mem_valueField_extensionEmbedding (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (Q : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (j : Ω ≃ₐ[k] Ω)
    (ho : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) Q) :
    ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Z.Qb.fieldRange a, j f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z Q := by
  set F := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b
  have hD : ∀ f : F, (f : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (Set.range Z.b)) →
      Z.Qb f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z (Z.den.1 ⟨f, hf, rfl⟩)
  have hM : F ≤ ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z Q).comap ((j : Ω →ₐ[k] Ω).comp Z.Qb)).map F.val := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.le_of_affineModel_subset Z fun g hg => ⟨⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel.le_restrictScalars Z.hA₁.1 hg)⟩, ?_, rfl⟩
      have hC := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.mem_firstChart_of_mem_affineModel Z hg
      have e := ho.1.1 ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel.le_restrictScalars Z.hA₁.1 hg)⟩ ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hC⟩
        ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      show j (Z.Qb _) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z Q
      rw [show j (Z.Qb ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel.le_restrictScalars Z.hA₁.1 hg)⟩) = Q.1 ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hC⟩ from e.symm]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_fst_mem_closure_valueRing Z Q _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
      refine ⟨⟨Y.u, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedVar_mem_adjoinParams_gaussVar Z⟩, ?_, rfl⟩
      show j (Z.Qb _) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z Q
      have e := ho.2 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0⟩ rfl
      rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_distinguishedVar, ← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero Z, show j (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0) = Q.2 0 from e]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_snd_mem_closure_valueRing Z Q _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨Z.b i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.gaussVar_mem_adjoinParams Z i⟩, ?_, rfl⟩
      show j (Z.Qb _) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z Q
      have e := ho.2 i.succ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i.succ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z i.succ⟩ rfl
      rw [Z.Qb_b i _ rfl, ← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_succ Z, show j (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i.succ) = Q.2 i.succ from e]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_snd_mem_closure_valueRing Z Q _
  have hQ : ∀ f : F, j (Z.Qb f) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z Q := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_mem_of_le_map_comap ((j : Ω →ₐ[k] Ω).comp Z.Qb) _ hM
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Z.Qb.fieldRange a ≤ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z Q).comap (j : Ω →ₐ[k] Ω) := by
    refine sup_le ?_ ?_
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact hQ f
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (a i) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z Q
      have e := ho.1.2 i ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing Z.R₁ i⟩ rfl rfl
      rw [show j (a i) = Q.1 ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ from e.symm]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_fst_mem_closure_valueRing Z Q _
  exact fun f => hle f.2

end
end BallDynamics.GenericPush.ValueRing
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
