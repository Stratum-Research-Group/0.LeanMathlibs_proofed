import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LocalizationAtUnitNorm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PushMapsUnitBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPointsInLevelSix
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

abbrev chartSupParams (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω := Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append a Y.c))

theorem chart_ring_le_chartSupParams (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Z.R₁.R ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z := le_sup_left

theorem append_mem_chartSupParams (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (i : Fin (N + X.e)) : Fin.append a Y.c i ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z :=
  (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) _ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem mem_fieldRange_extensionEmbedding_of_mem_chart (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : ∀ f ∈ Z.R₁.R, f ∈ Z.Qb.fieldRange := fun _ hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring Z.R₁ hf

def pointOnChartSupParams (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (v : Fin (N + X.e) → Ω) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.pointOnAdjoin Z.R₁.R (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.mem_fieldRange_extensionEmbedding_of_mem_chart Z) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_params_append_shiftVar Z) P v

variable {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y}

theorem pointOnChartSupParams_apply_of_mem_chart (P : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (v : Fin (N + X.e) → Ω) (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) (hf : (f : Ω) ∈ Z.R₁.R) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams Z P v f = P ⟨f, hf⟩ := by
  have e := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple Z.R₁.R (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.mem_fieldRange_extensionEmbedding_of_mem_chart Z) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_params_append_shiftVar Z) P v f (MvPolynomial.C ⟨f, hf⟩) (by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple_apply])
  rw [eval₂_C] at e
  exact e

theorem pointOnChartSupParams_apply_of_eq_append (P : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (v : Fin (N + X.e) → Ω) (i : Fin (N + X.e)) (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z)
    (hf : (f : Ω) = Fin.append a Y.c i) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams Z P v f = v i := by
  have e := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple Z.R₁.R (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.mem_fieldRange_extensionEmbedding_of_mem_chart Z) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_params_append_shiftVar Z) P v f (MvPolynomial.X i) (by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalAtTuple_apply, hf])
  rw [eval₂_X] at e
  exact e

theorem chartSupParams_norm_le_one (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) : ‖(f : Ω)‖ ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_le_one_of_mem_sup_adjoin Z.R₁ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_params_append_shiftVar Z) f.2

theorem pointOnChartSupParams_apply_eq_eval₂ (P : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (v : Fin (N + X.e) → Ω) (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) (Pg : MvPolynomial (Fin (N + X.e)) Z.R₁.R)
    (hPg : (f : Ω) = eval₂ (Z.R₁.R.val : Z.R₁.R →+* Ω) (Fin.append a Y.c) Pg) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams Z P v f = eval₂ (P : Z.R₁.R →+* Ω) v Pg :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.pointOnAdjoin_eq_eval₂_of_eq_evalAtTuple Z.R₁.R (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.mem_fieldRange_extensionEmbedding_of_mem_chart Z) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_params_append_shiftVar Z) P v f Pg hPg

theorem norm_pointOnChartSupParams_le_one_and_lt_one (P : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hP : ∀ f : Z.R₁.R, ‖P f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P f‖ < 1))
    (v : Fin (N + X.e) → Ω) (hv : ∀ i, ‖v i‖ ≤ 1) (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) :
    ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams Z P v f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams Z P v f‖ < 1) := by
  obtain ⟨Pg, hPg⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin Z.R₁.R (Fin.append a Y.c) f.2
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams_apply_eq_eval₂ P v f Pg hPg, eval₂_eq']
  have hvp : ∀ d : Fin (N + X.e) →₀ ℕ, ‖∏ i, v i ^ d i‖ ≤ 1 := fun d => by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv l))
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_sum_le_one _ _ fun d _ => ?_, fun hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_⟩
  · rw [norm_mul]; exact mul_le_one₀ (hP _).1 (norm_nonneg _) (hvp d)
  · have hc : ‖((Pg.coeff d : Z.R₁.R) : Ω)‖ < 1 := by
      have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_coeff_le_nnnorm_eval₂_of_isGaussTuple Z.R₁.R (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.mem_fieldRange_extensionEmbedding_of_mem_chart Z) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_params_append_shiftVar Z) Pg d
      rw [← hPg] at h
      have h' : ‖((Pg.coeff d : Z.R₁.R) : Ω)‖ ≤ ‖(f : Ω)‖ := by exact_mod_cast h
      exact h'.trans_lt hf
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hvp d)) ((hP _).2 hc)

theorem norm_sub_pointOnChartSupParams_lt_one (P P₀ : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hP₀ : ∀ f, ‖P₀ f‖ ≤ 1) (hNormSubLtOne : ∀ f, ‖P f - P₀ f‖ < 1)
    (v v₀ : Fin (N + X.e) → Ω) (hv : ∀ i, ‖v i‖ ≤ 1) (hv₀ : ∀ i, ‖v₀ i‖ ≤ 1) (hvv : ∀ i, ‖v i - v₀ i‖ < 1)
    (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) : ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams Z P v f - Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams Z P₀ v₀ f‖ < 1 := by
  obtain ⟨Pg, hPg⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin Z.R₁.R (Fin.append a Y.c) f.2
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams_apply_eq_eval₂ P v f Pg hPg, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams_apply_eq_eval₂ P₀ v₀ f Pg hPg]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_eval₂_sub_eval₂_lt_one (P : Z.R₁.R →+* Ω) (P₀ : Z.R₁.R →+* Ω) v v₀ hNormSubLtOne hP₀ hv hv₀ hvv Pg

theorem isIntegrallyClosed_chartSupParams [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) : IsIntegrallyClosed (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings.isIntegrallyClosed_sup_adjoin_of_isGaussTuple Z.R₁ ((Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hB.ground) _ Z.R₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGaussTuple_params_append_shiftVar Z)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
