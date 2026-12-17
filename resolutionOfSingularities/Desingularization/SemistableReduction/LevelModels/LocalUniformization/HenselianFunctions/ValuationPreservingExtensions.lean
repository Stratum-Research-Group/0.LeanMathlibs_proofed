import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinedLetters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtendedAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleStability
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem isIsometricPoint_of_norm_eq {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (h : ∀ x, ‖P x‖ = ‖(x : Ω)‖) :
    IsIsometricPoint (restrictValuation (normValuation Ω) L) P := fun x => by
  change ‖P x‖₊ = ‖(x : Ω)‖₊
  exact NNReal.eq (by simpa using h x)

theorem preservesValuation_of_norm_eq {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (h : ∀ x, ‖P x‖ = ‖(x : Ω)‖) :
    PreservesValuation (normValuation Ω) P := fun x => by
  change ‖P x‖₊ = ‖(x : Ω)‖₊
  exact NNReal.eq (by simpa using h x)

theorem algHom_ext_of_baseInclusion {P Q : adjoinParams K a →ₐ[k] Ω} (hK : ∀ f : K, P (baseInclusion K a f) = Q (baseInclusion K a f))
    (ha : ∀ i, P ⟨a i, mem_adjoinParams K a i⟩ = Q ⟨a i, mem_adjoinParams K a i⟩) : P = Q :=
  ext_of_eq_on_tuple (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) le_rfl hK ha

theorem val_comp_baseInclusion : (adjoinParams K a).val.comp (baseInclusion K a) = K.val := by
  ext x; rfl

theorem norm_eq_of_close_on_base (hG : IsGaussTuple (normValuation Ω) K.val a 1) {P Q : adjoinParams K a →ₐ[k] Ω} (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖)
    (hK : ∀ f : K, f ≠ 0 → ‖Q (baseInclusion K a f) - P (baseInclusion K a f)‖ < ‖P (baseInclusion K a f)‖)
    (ha : ∀ i, Q ⟨a i, mem_adjoinParams K a i⟩ = P ⟨a i, mem_adjoinParams K a i⟩) : ∀ x, ‖Q x‖ = ‖(x : Ω)‖ := by
  have hsg : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HasSameLeadingTerms (P.comp (baseInclusion K a)) (Q.comp (baseInclusion K a)) := fun f hf => hK f hf
  have hGP := isGaussTuple_comp_of_isometry (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) hG P hP
  have hGQ := isGaussTuple_of_hasSameLeadingTerms hsg hGP
  have hφ : ∀ x : K, ‖(Q.comp (baseInclusion K a)) x‖ = ‖(x : Ω)‖ := fun x => by
    rw [hsg.norm_eq x]; exact hP _
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) le_rfl
    (fun _ => by simp) hG hφ hGQ
  have e : ψ = Q := algHom_ext_of_baseInclusion (fun f => h1 f) (fun i => by rw [h2, ha])
  rw [← e]; exact h3

theorem exists_algEquiv_norm_eq_extending (hB : IsLargeExtension k Ω) (hK : Algebra.EssFiniteType k K) {P : adjoinParams K a →ₐ[k] Ω}
    (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : adjoinParams K a, j f = P f :=
  hB.ext (adjoinParams K a) (trdeg_adjoinParams_lt_countable_cardinal K a hK) P hP

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
