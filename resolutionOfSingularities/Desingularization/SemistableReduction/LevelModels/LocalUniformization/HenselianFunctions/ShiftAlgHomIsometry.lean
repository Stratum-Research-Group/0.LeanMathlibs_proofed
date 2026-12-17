import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LawTripleFamilySums
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationPreservingExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationMaps
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : FormalFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem norm_shiftAlgHom (f : L) : ‖shiftAlgHom A hG z' j hz f‖ = ‖(f : Ω)‖ := by
  have h := nnnorm_shiftAlgHom A hG z' j hz f
  exact congrArg (fun x : ℝ≥0 => (x : ℝ)) h

theorem exists_algEquiv_norm_eq_extending_shiftAlgHom (hBig : IsLargeExtension k Ω) : ∃ g : Ω ≃ₐ[k] Ω, (∀ x, ‖g x‖ = ‖x‖) ∧
    (∀ f : L, g f = shiftAlgHom A hG z' j hz f) ∧ ∀ i, g (a i) = a i := by
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.exists_isometric_extension_of_isGaussTuple (le_sup_left : L ≤ adjoinParams L a)
    (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.mem_adjoinParams L a) le_rfl (fun _ => one_pos) hG (norm_shiftAlgHom A hG z' j hz)
    (isGaussTuple_shiftAlgHom A hG z' j hz)
  obtain ⟨B, hB, -⟩ := A.Sg_aff
  have hEssFiniteType : Algebra.EssFiniteType k L := IsAffineModel.essFiniteType hB
  obtain ⟨g, hg1, hg2⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions.exists_algEquiv_norm_eq_extending hBig hEssFiniteType hψ3
  refine ⟨g, hg1, fun f => ?_, fun i => ?_⟩
  · have h := hg2 (IntermediateField.inclusion (le_sup_left : L ≤ adjoinParams L a) f)
    rw [hψ1] at h
    exact h
  · have h := hg2 ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.mem_adjoinParams L a i⟩
    rw [hψ2] at h
    exact h

end
end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
