import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.NormalizedTube
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.LogCoordinateBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.NormalizedBlowups.NormalizedTubeCenter
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.SemistableCharts.ValuationCenter
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_normalizedTube_of_hasCenter {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {R R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ F.X) (hd : Dominates R R₀)
    {z : SeminormPoint vk K} (hzR : z.R = ⊤) (hcR : z.HasCenter R) (hZ : (1 : K) ∉ span R {algebraMap k K F.ϖ}) : z ∈ F.normalizedTube := by
  have hc₀ : z.HasCenter R₀ := hasCenter_of_dominates hcR hd
  have hXtop := top_mem_of_isSeparatedVariety F.var
  have hone : (1 : K) ∈ F.π ⊤ := by
    rw [F.const _ hXtop]
    exact one_mem_span_of_inv_mem (Submodule.subset_span rfl) (boundaryConstant_ne_zero F) trivial
  have hm₀ : algebraMap k K F.ϖ ∈ F.π R₀ := by rw [F.const _ hR₀]; exact Submodule.subset_span rfl
  have hm : algebraMap k K F.ϖ ∈ R := hd.1 (apply_subset_of_isCoherentIdealSheaf F.var F.idl hR₀ hm₀)
  have hnu : ¬ IsUnitIn R (algebraMap k K F.ϖ) := fun hu => hZ (one_mem_span_of_inv_mem (Submodule.subset_span rfl) hu.2.1 hu.2.2)
  have hlt : z.v (algebraMap k K F.ϖ) < 1 := (hcR.2 _ hm).2.2 hnu
  have hzϖ : z.v (algebraMap k K F.ϖ) = Real.exp (-1) := by
    rcases z.triv with h | h
    · rw [h, F.nrm]
    · exact absurd (h F.ϖ fun h0 => boundaryConstant_ne_zero F (by rw [h0, map_zero])) hlt.ne
  have hG : IsGreatest {t' | ∃ R' ∈ F.X, z.HasCenter R' ∧ ∃ f ∈ F.π R', t' = z.v f} (Real.exp (-1)) := by
    refine ⟨⟨R₀, hR₀, hc₀, algebraMap k K F.ϖ, hm₀, hzϖ.symm⟩, ?_⟩
    rintro _ ⟨R', hR', hc', f, hf, rfl⟩
    rw [F.const _ hR'] at hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    rw [Subalgebra.smul_def, smul_eq_mul, z.mul _ (mem_support_of_support_eq_top hzR _) _ (mem_support_of_support_eq_top hzR _), hzϖ]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hc'.2 a a.2).1
  refine ⟨⟨by rw [hzR]; exact hXtop, by rw [hzR]; exact hone, R₀, hR₀, hc₀⟩, ?_⟩
  unfold idealNorm
  rw [hG.csSup_eq]

end Desingularization.SemistableReduction.NormalizedBlowups.NormalizedTubeCenter

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.SemistableCharts.ValuationCenter

theorem exists_normalizedBlowup_hasLogCoordinates {kk : Type u} [Field kk] (g : RankOneBase kk) (hVT : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest g.vE) {K : Type u} [Field K] [Algebra g.Eb K]
    (F : EquivariantVarietyWithBoundary g.vE K 0) (c : PresentationChain F F.X) (hc : c.M = []) (hπ : F.π = groundConstantIdealOnBase g K) (hE : ExtendsEquivalenceOnSector F c)
    (hNV : ∀ I : IdealSheaf g.vE K, IsCoherentIdealSheaf F.X I → IsSeparatedVariety (normalizedBlowup F.X I)) :
    ∃ I : IdealSheaf g.vE K, IsCoherentIdealSheaf F.X I ∧ IsCosupportedIn F.X I (groundConstantIdealOnBase g K) ∧ IsSeparatedVariety (normalizedBlowup F.X I) ∧ ∀ R ∈ normalizedBlowup F.X I, HasLogCoordinates (groundConstantIdealOnBase g K) R := by
  have hQπ : F.IsAdmissibleIdeal F.X F.π := ⟨F.idl, F.πinv, fun R hR f hf => by
    rw [pullback_eq_of_mem F.var F.idl hR] at hf
    exact ⟨Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.apply_subset_of_isCoherentIdealSheaf F.var F.idl hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩⟩
  have hst : c.IsStableIdeal F.X F.π := ⟨hQπ, fun m hm => by simp [hc] at hm⟩
  obtain ⟨I, hIst, hsee, -⟩ := hE F.π F.π F.π F.π (1 / 3) (1 / 2) hst hst hst hst (by norm_num) (by norm_num)
    (fun w hw hle => by
      exfalso
      rw [hw.2] at hle
      linarith [Real.exp_pos (-1)])
  have hQI := hIst.1
  have hWvar := hNV I hQI.1
  have hWunit : ∀ R ∈ F.X, (1 : K) ∈ I R → R ∈ normalizedBlowup F.X I := fun R hR h1 => Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.mem_normalizedBlowup_of_one_mem F.var hQI.1 hR h1
  have hover : ∀ R ∈ normalizedBlowup F.X I, ∃ R₀ ∈ F.X, Dominates R R₀ :=
    fun R ⟨R₀, hR₀, _, _, _, _, _, _, hd⟩ => ⟨R₀, hR₀, hd⟩
  have hpull : ∀ R ∈ normalizedBlowup F.X I, pullback F.X F.π R = groundConstantIdealOnBase g K R := fun R hR => by
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    exact pullback_eq_span_of_forall_eq_span F.var (S := {algebraMap g.Eb K g.π}) (fun R' _ => by rw [hπ]; rfl) (isLocalSubalgebra_of_mem hWvar hR) hR₀ hd
  have hunitI : ∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R := by
    intro R hR h1
    have h2 : (1 : K) ∈ pullback F.X F.π R := by rw [pullback_eq_of_mem F.var F.idl hR]; exact h1
    have := one_mem_span_of_one_mem_radical (hQI.2.2 R hR h2)
    rwa [Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.span_apply_eq_of_isCoherentIdealSheaf F.var hQI.1 hR] at this
  have hgood : ∀ R ∈ normalizedBlowup F.X I, HasLogCoordinates (pullback F.X F.π) R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hover R hR
    have hloc := isLocalSubalgebra_of_mem hWvar hR
    by_cases hZ : (1 : K) ∈ pullback F.X F.π R
    · have h1 := one_mem_of_one_mem_pullback F.var F.idl hloc hR₀ hd hZ
      have hR₀W : R₀ ∈ normalizedBlowup F.X I := hWunit R₀ hR₀ (hunitI R₀ hR₀ h1)
      have e : R = R₀ := eq_of_dominates_of_dominates hWvar hloc hR hR₀W (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R) hd
      subst e
      have hg := F.reg R hR₀ h1
      unfold HasLogCoordinates at hg ⊢
      rwa [pullback_eq_of_mem F.var F.idl hR₀]
    · obtain ⟨A, hA, hRA, -⟩ := exists_isAffineChart_of_mem hWvar hR
      obtain ⟨z, hzR, hcz⟩ := hVT.ex (⟨A, hA, hRA⟩ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R)
      have hzL : z ∈ F.normalizedTube := Desingularization.SemistableReduction.NormalizedBlowups.NormalizedTubeCenter.mem_normalizedTube_of_hasCenter F hR₀ hd hzR hcz (by
        rwa [pullback_eq_span_of_forall_eq_span F.var F.const hloc hR₀ hd] at hZ)
      obtain ⟨R', hR', hc', C, -⟩ := hsee z hzL
      rw [hasCenter_unique hWvar hzR hR hR' hcz hc']
      exact ⟨C⟩
  refine ⟨I, hQI.1, fun R hR f hf => hQI.2.2 R hR (by rw [pullback_eq_of_mem F.var F.idl hR, hπ]; exact hf), hWvar, fun R hR => ?_⟩
  have := hgood R hR
  unfold HasLogCoordinates at this ⊢
  rwa [hpull R hR] at this

end Desingularization.SemistableReduction.LevelIdeals
