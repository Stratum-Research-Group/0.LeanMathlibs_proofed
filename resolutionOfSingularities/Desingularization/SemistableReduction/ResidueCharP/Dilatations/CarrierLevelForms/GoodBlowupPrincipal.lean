import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.BoundaryIdealUnit
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.IdealNormPullback
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

theorem RestrictedLocalization.boundaryIdeal_eq_groundConstantIdealOnBase {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) : ∀ R ∈ A.F.X, A.F.π R = groundConstantIdealOnBase g A.K R := by
  intro R hR
  rw [A.F.const R hR]
  unfold groundConstantIdealOnBase
  have hv : g.vE A.F.ϖ = g.vE g.π := NNReal.coe_injective (A.F.nrm.trans g.nrm.symm)
  have hπ0 : g.vE g.π ≠ 0 := by
    intro h
    have := g.nrm
    rw [h] at this
    simp at this
    exact (Real.exp_pos (-1)).ne' this.symm
  have hπne : g.π ≠ 0 := g.π_ne
  have hϖne : A.F.ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact hπ0 hv.symm
  set u : g.Eb := A.F.ϖ / g.π with hu
  have hvu : g.vE u = 1 := by rw [hu, map_div₀, hv, div_self hπ0]
  have hvu' : g.vE u⁻¹ = 1 := by rw [map_inv₀, hvu, inv_one]
  have hu1 : (⟨u, hvu.le⟩ : g.vE.integer) • (algebraMap g.Eb A.K g.π) = algebraMap g.Eb A.K A.F.ϖ := by
    rw [Algebra.smul_def]
    show algebraMap g.Eb A.K u * algebraMap g.Eb A.K g.π = _
    rw [← map_mul, hu, div_mul_cancel₀ _ hπne]
  have hu2 : (⟨u⁻¹, hvu'.le⟩ : g.vE.integer) • (algebraMap g.Eb A.K A.F.ϖ) = algebraMap g.Eb A.K g.π := by
    rw [Algebra.smul_def]
    show algebraMap g.Eb A.K u⁻¹ * algebraMap g.Eb A.K A.F.ϖ = _
    rw [← map_mul, hu, inv_div, div_mul_cancel₀ _ hϖne]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, ← hu1]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, ← hu2]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span rfl)

end Desingularization.SemistableReduction.LevelIdeals
