import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.ValuationCenters
open scoped NNReal
namespace Desingularization.SemistableReduction.SemistableCharts.ValuationCenter
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem boundaryConstant_ne_zero {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) : algebraMap k K F.ϖ ≠ 0 := by
  refine (map_ne_zero _).2 fun h => ?_
  have := F.nrm
  rw [h, map_zero, NNReal.coe_zero] at this
  exact (Real.exp_pos (-1)).ne this

theorem exists_mem_normalizedTube_hasCenter {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {R R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ F.X) (hd : Dominates R R₀)
    (w : Valuation K ℝ≥0) (hw : ∀ c : k, w (algebraMap k K c) = vk c)
    (hc : ∀ x ∈ R, w x ≤ 1 ∧ (w x < 1 ↔ ¬ IsUnitIn R x)) : ∃ z ∈ F.normalizedTube, z.R = ⊤ ∧ z.HasCenter R := by
  let z : SeminormPoint vk K := pointOfValuation w hw
  have hzR : z.R = ⊤ := rfl
  have hzv : ∀ x, z.v x = ((w x : ℝ≥0) : ℝ) := fun _ => rfl
  have hcR : z.HasCenter R := ⟨le_top, fun f hf => ⟨by rw [hzv]; exact_mod_cast (hc f hf).1, by
    rw [hzv, ← (hc f hf).2]; exact_mod_cast Iff.rfl⟩⟩
  have hc₀ : z.HasCenter R₀ := hasCenter_of_dominates hcR hd
  have hXtop := top_mem_of_isSeparatedVariety F.var
  have hone : (1 : K) ∈ F.π ⊤ := by
    rw [F.const _ hXtop]
    exact one_mem_span_of_inv_mem (Submodule.subset_span rfl) (boundaryConstant_ne_zero F) trivial
  have hzϖ : z.v (algebraMap k K F.ϖ) = Real.exp (-1) := by rw [hzv, hw, F.nrm]
  have hG : IsGreatest {t' | ∃ R' ∈ F.X, z.HasCenter R' ∧ ∃ f ∈ F.π R', t' = z.v f} (Real.exp (-1)) := by
    refine ⟨⟨R₀, hR₀, hc₀, algebraMap k K F.ϖ, by rw [F.const _ hR₀]; exact Submodule.subset_span rfl, hzϖ.symm⟩, ?_⟩
    rintro _ ⟨R', hR', hc', f, hf, rfl⟩
    rw [F.const _ hR'] at hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    rw [Subalgebra.smul_def, smul_eq_mul, z.mul _ (mem_support_of_support_eq_top hzR _) _ (mem_support_of_support_eq_top hzR _), hzϖ]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hc'.2 a a.2).1
  refine ⟨z, ⟨⟨hXtop, hone, R₀, hR₀, hc₀⟩, ?_⟩, hzR, hcR⟩
  unfold idealNorm
  rw [hG.csSup_eq]

end Desingularization.SemistableReduction.SemistableCharts.ValuationCenter
