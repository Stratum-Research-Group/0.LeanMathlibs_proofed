import Desingularization.SemistableReduction.StableCharts.LineSeriesGroupLaw
import Desingularization.SemistableReduction.StableCharts.OverValuationNorms
import Desingularization.SemistableReduction.StableCharts.HenselizationMap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace BoundedCoefficients
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : FormalFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem norm_translateAlgHom (f : L) : ‖translateAlgHom A hG z' j hz f‖ = ‖(f : Ω)‖ := by
  have h := nnnorm_translateAlgHom A hG z' j hz f
  exact congrArg (fun x : ℝ≥0 => (x : ℝ)) h

theorem exists_algEquiv_isometry_extends_translateAlgHom (hBig : LargeField k Ω) : ∃ g : Ω ≃ₐ[k] Ω, (∀ x, ‖g x‖ = ‖x‖) ∧
    (∀ f : L, g f = translateAlgHom A hG z' j hz f) ∧ ∀ i, g (a i) = a i := by
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := Desingularization.SemistableReduction.EquivariantActions.ShiftAction.exists_isometric_extension_of_isGaussTuple (le_sup_left : L ≤ adjoinTuple L a)
    (Desingularization.SemistableReduction.EquivariantActions.ActionExtension.apply_mem_adjoinTuple L a) le_rfl (fun _ => one_pos) hG (norm_translateAlgHom A hG z' j hz)
    (isGaussTuple_translateAlgHom A hG z' j hz)
  obtain ⟨B, hB, -⟩ := A.Sg_aff
  have hEssFiniteType : Algebra.EssFiniteType k L := IsAffineModel.essFiniteType hB
  obtain ⟨g, hg1, hg2⟩ := Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation.exists_isometric_algEquiv_extending hBig hEssFiniteType hψ3
  refine ⟨g, hg1, fun f => ?_, fun i => ?_⟩
  · have h := hg2 (IntermediateField.inclusion (le_sup_left : L ≤ adjoinTuple L a) f)
    rw [hψ1] at h
    exact h
  · have h := hg2 ⟨a i, Desingularization.SemistableReduction.EquivariantActions.ActionExtension.apply_mem_adjoinTuple L a i⟩
    rw [hψ2] at h
    exact h

end
end BoundedCoefficients
end Desingularization.SemistableReduction.FormalFlows
