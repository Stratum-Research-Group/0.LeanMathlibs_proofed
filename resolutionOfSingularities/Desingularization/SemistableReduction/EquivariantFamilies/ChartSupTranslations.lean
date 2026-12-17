import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.LocalizationAtUnitNorm
import Desingularization.SemistableReduction.StableCharts.GenericShiftOnBalls
import Desingularization.SemistableReduction.StableCharts.BallPointLevels
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

abbrev chartSupTranslations (Z : LaterGaussExtension Y) : Subalgebra k Ω := Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c))

theorem chart_localRing_le_chartSupTranslations (Z : LaterGaussExtension Y) : Z.R₁.R ≤ chartSupTranslations Z := le_sup_left

theorem append_mem_chartSupTranslations (Z : LaterGaussExtension Y) (i : Fin (N + X.e)) : Fin.append a Y.c i ∈ chartSupTranslations Z :=
  (le_sup_right : Algebra.adjoin k _ ≤ chartSupTranslations Z) (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem mem_fieldRange_extendedEmbedding_of_mem_chart (Z : LaterGaussExtension Y) : ∀ f ∈ Z.R₁.R, f ∈ Z.Qb.fieldRange :=
  fun _ hf => MonomialElements.mem_of_mem_localRing Z.R₁ hf

def pointOnChartSup (Z : LaterGaussExtension Y) (P : Z.R₁.R →ₐ[k] Ω) (v : Fin (N + X.e) → Ω) : chartSupTranslations Z →ₐ[k] Ω :=
  MonomialElements.pointOnAdjoin Z.R₁.R (mem_fieldRange_extendedEmbedding_of_mem_chart Z) (isGaussTuple_append_translationVariables Z) P v

variable {Z : LaterGaussExtension Y}

theorem pointOnChartSup_of_mem_chart (P : Z.R₁.R →ₐ[k] Ω) (v : Fin (N + X.e) → Ω) (f : chartSupTranslations Z) (hf : (f : Ω) ∈ Z.R₁.R) :
    pointOnChartSup Z P v f = P ⟨f, hf⟩ := by
  have e := MonomialElements.pointOnAdjoin_eq_eval₂ Z.R₁.R (mem_fieldRange_extendedEmbedding_of_mem_chart Z) (isGaussTuple_append_translationVariables Z) P v f (MvPolynomial.C ⟨f, hf⟩)
    (by simp [MonomialElements.evalAtTuple_apply])
  rw [eval₂_C] at e
  exact e

theorem pointOnChartSup_of_eq_append (P : Z.R₁.R →ₐ[k] Ω) (v : Fin (N + X.e) → Ω) (i : Fin (N + X.e)) (f : chartSupTranslations Z)
    (hf : (f : Ω) = Fin.append a Y.c i) : pointOnChartSup Z P v f = v i := by
  have e := MonomialElements.pointOnAdjoin_eq_eval₂ Z.R₁.R (mem_fieldRange_extendedEmbedding_of_mem_chart Z) (isGaussTuple_append_translationVariables Z) P v f (MvPolynomial.X i)
    (by simp [MonomialElements.evalAtTuple_apply, hf])
  rw [eval₂_X] at e
  exact e

theorem chartSupTranslations_norm_le_one (f : chartSupTranslations Z) : ‖(f : Ω)‖ ≤ 1 := BallPointLevels.norm_le_one_of_mem_sup_adjoin Z.R₁ (isGaussTuple_append_translationVariables Z) f.2

theorem pointOnChartSup_eq_eval₂ (P : Z.R₁.R →ₐ[k] Ω) (v : Fin (N + X.e) → Ω) (f : chartSupTranslations Z)
    (Pg : MvPolynomial (Fin (N + X.e)) Z.R₁.R)
    (hPg : (f : Ω) = eval₂ (Z.R₁.R.val : Z.R₁.R →+* Ω) (Fin.append a Y.c) Pg) :
    pointOnChartSup Z P v f = eval₂ (P : Z.R₁.R →+* Ω) v Pg :=
  MonomialElements.pointOnAdjoin_eq_eval₂ Z.R₁.R (mem_fieldRange_extendedEmbedding_of_mem_chart Z) (isGaussTuple_append_translationVariables Z) P v f Pg hPg

theorem norm_pointOnChartSup_le_one_and_lt_one (P : Z.R₁.R →ₐ[k] Ω) (hP : ∀ f : Z.R₁.R, ‖P f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P f‖ < 1))
    (v : Fin (N + X.e) → Ω) (hv : ∀ i, ‖v i‖ ≤ 1) (f : chartSupTranslations Z) :
    ‖pointOnChartSup Z P v f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖pointOnChartSup Z P v f‖ < 1) := by
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eq_eval₂_of_mem_sup_adjoin Z.R₁.R (Fin.append a Y.c) f.2
  rw [pointOnChartSup_eq_eval₂ P v f Pg hPg, eval₂_eq']
  have hvp : ∀ d : Fin (N + X.e) →₀ ℕ, ‖∏ i, v i ^ d i‖ ≤ 1 := fun d => by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv l))
  refine ⟨BallPointLevels.norm_sum_le_one _ _ fun d _ => ?_, fun hf => MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_⟩
  · rw [norm_mul]; exact mul_le_one₀ (hP _).1 (norm_nonneg _) (hvp d)
  · have hc : ‖((Pg.coeff d : Z.R₁.R) : Ω)‖ < 1 := by
      have h := MonomialElements.nnnorm_coeff_le_nnnorm_eval₂_of_isGaussTuple Z.R₁.R (mem_fieldRange_extendedEmbedding_of_mem_chart Z) (isGaussTuple_append_translationVariables Z) Pg d
      rw [← hPg] at h
      have h' : ‖((Pg.coeff d : Z.R₁.R) : Ω)‖ ≤ ‖(f : Ω)‖ := by exact_mod_cast h
      exact h'.trans_lt hf
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hvp d)) ((hP _).2 hc)

theorem norm_pointOnChartSup_sub_lt_one (P P₀ : Z.R₁.R →ₐ[k] Ω) (hP₀ : ∀ f, ‖P₀ f‖ ≤ 1) (hPNear : ∀ f, ‖P f - P₀ f‖ < 1)
    (v v₀ : Fin (N + X.e) → Ω) (hv : ∀ i, ‖v i‖ ≤ 1) (hv₀ : ∀ i, ‖v₀ i‖ ≤ 1)
    (hvv : ∀ i, ‖v i - v₀ i‖ < 1)
    (f : chartSupTranslations Z) : ‖pointOnChartSup Z P v f - pointOnChartSup Z P₀ v₀ f‖ < 1 := by
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eq_eval₂_of_mem_sup_adjoin Z.R₁.R (Fin.append a Y.c) f.2
  rw [pointOnChartSup_eq_eval₂ P v f Pg hPg, pointOnChartSup_eq_eval₂ P₀ v₀ f Pg hPg]
  exact norm_eval₂_sub_eval₂_lt_one (P : Z.R₁.R →+* Ω) (P₀ : Z.R₁.R →+* Ω) v v₀ hPNear hP₀ hv hv₀ hvv Pg

theorem isIntegrallyClosed_chartSupTranslations [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) :
    IsIntegrallyClosed (chartSupTranslations Z) :=
  Desingularization.SemistableReduction.Charts.AdjoinChartSubalgebras.isIntegrallyClosed_localRing_sup_adjoin_range Z.R₁
    ((Desingularization.SemistableReduction.Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase (Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics.normValuation_algebraMap_eq_one hB)) _ Z.R₁) (isGaussTuple_append_translationVariables Z)

end
end Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
