import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingActionExtension
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianActionSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding IsStartingAction StandingHypotheses startingAction isStartingAction_startingAction eq_startingAction_of_isStartingAction exists_extension_startingAction_fixing_params isGaussTuple_of_le le_sup_adjoin_simple le_adjoinParams sup_adjoin_le_adjoinParams adjoinParams_le_adjoinParams_sup adjoinParams_sup_le_sup_adjoin param_mem_adjoinParams_sup param_mem_adjoinParams mem_sup_adjoin_simple_of_fin_one u_mem_adjoinParams_sup hasSameLeadingTerms_comp_inclusion isIsometricPoint_adjoinValuation_val
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} {Ch : ValuationChart (normValuation (OfResidueField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : OfResidueField κ} {N : ℕ} {a : Fin N → OfResidueField κ}

theorem isGaussTuple_of_le {L M : IntermediateField k (OfResidueField κ)} (h : L ≤ M) {b : Fin N → OfResidueField κ}
    {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation (OfResidueField κ)) M.val b ρ) : IsGaussTuple (normValuation (OfResidueField κ)) L.val b ρ := by
  refine ⟨hG.1, fun p d => ?_⟩
  have := hG.2 (p.map (IntermediateField.inclusion h)) d
  rw [coeff_map, eval₂_map] at this
  exact this

section
variable (K u a)
theorem le_adjoinParams : K ≤ adjoinParams K a := le_sup_left
theorem param_mem_adjoinParams (i : Fin N) : a i ∈ adjoinParams K a := (le_sup_right : adjoin k (range a) ≤ adjoinParams K a)
  (subset_adjoin k _ ⟨i, rfl⟩)
theorem adjoinParams_le_adjoinParams_sup : adjoinParams K a ≤ adjoinParams (K ⊔ k⟮u⟯) a := sup_le_sup_right (le_sup_adjoin_simple u) _
theorem sup_adjoin_le_adjoinParams : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) ≤ adjoinParams (K ⊔ k⟮u⟯) a := le_sup_left
theorem generator_mem_adjoinParams_sup (i : Fin 1) : (![u] : Fin 1 → OfResidueField κ) i ∈ adjoinParams (K ⊔ k⟮u⟯) a := sup_adjoin_le_adjoinParams K u a (vecCons_apply_mem_sup_adjoin_simple u i)
theorem param_mem_adjoinParams_sup (i : Fin N) : a i ∈ adjoinParams (K ⊔ k⟮u⟯) a := adjoinParams_le_adjoinParams_sup K u a (param_mem_adjoinParams K a i)
theorem adjoinParams_sup_le_sup_adjoin : adjoinParams (K ⊔ k⟮u⟯) a ≤ adjoinParams K a ⊔ adjoin k (range (![u] : Fin 1 → OfResidueField κ)) := by
  refine sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) (le_sup_right.trans le_sup_left)
  refine adjoin_le_iff.2 fun x hx => ?_
  rw [mem_singleton_iff.1 hx]
  exact (le_sup_right : adjoin k (range (![u] : Fin 1 → OfResidueField κ)) ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)
end

theorem hasSameLeadingTerms_comp_inclusion {M M' : IntermediateField k (OfResidueField κ)} (h : M ≤ M')
    {P Q : M' →ₐ[k] OfResidueField κ} (hPQ : HasSameLeadingTerms P Q) :
    HasSameLeadingTerms (P.comp (IntermediateField.inclusion h)) (Q.comp (IntermediateField.inclusion h)) :=
  fun f hf => hPQ _ (fun h0 => hf (Subtype.ext (by simpa using congrArg Subtype.val h0)))

variable [IsAlgClosed (OfResidueField κ)]

theorem exists_algHom_extending_shiftAction (H : StandingHypotheses Ch j r u) (ha : IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1)
    (hu : IsGaussTuple (normValuation (OfResidueField κ)) (adjoinParams K a).val ![u] (fun _ => r)) {s : OfResidueField κ} (hs : ‖s‖ ≤ 1) :
    ∃ ψ : adjoinParams (K ⊔ k⟮u⟯) a →ₐ[k] OfResidueField κ,
      (∀ x, ψ (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a) x) =
        shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val s x) ∧
      (∀ i, ψ ⟨a i, param_mem_adjoinParams_sup K u a i⟩ = a i) ∧ (∀ x, ‖ψ x‖ = ‖(x : OfResidueField κ)‖) ∧
      HasSameLeadingTerms (adjoinParams (K ⊔ k⟮u⟯) a).val ψ := by
  set A := shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val s
  have hA := shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms (C := Ch) (j := j) (r := r) H isIsometricPoint_val hs
  let Q := A.comp (IntermediateField.inclusion (le_sup_adjoin_simple u))
  have hKv : ((K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val).comp
      (IntermediateField.inclusion (le_sup_adjoin_simple u)) = K.val := AlgHom.ext fun _ => rfl
  have hsgQ : HasSameLeadingTerms K.val Q := by
    have := hasSameLeadingTerms_comp_inclusion (le_sup_adjoin_simple u) hA.2
    rwa [hKv] at this
  have hQ : ∀ x, ‖Q x‖ = ‖(x : OfResidueField κ)‖ := fun x => by rw [hsgQ.norm_eq]; rfl
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_isometric_extension_of_isGaussTuple (le_adjoinParams K a) (param_mem_adjoinParams K a) le_rfl (fun _ => by simp) ha hQ
    (isGaussTuple_of_hasSameLeadingTerms hsgQ ha)
  have hτc : τ.comp (IntermediateField.inclusion (le_adjoinParams K a)) = Q := AlgHom.ext hτ1
  have hsgτ : HasSameLeadingTerms (adjoinParams K a).val τ := by
    refine hasSameLeadingTerms_of_isGaussTuple_of_eq_on_tuple (le_adjoinParams K a) (param_mem_adjoinParams K a) le_rfl ha (fun _ => rfl) ?_ fun i => (hτ2 i).symm
    rw [hτc]; exact hsgQ
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := exists_isometric_extension_of_isGaussTuple (adjoinParams_le_adjoinParams_sup K u a) (generator_mem_adjoinParams_sup K u a) (adjoinParams_sup_le_sup_adjoin K u a) (fun _ => H.r0) hu
    hτ3 (isGaussTuple_of_hasSameLeadingTerms hsgτ hu)
  have hσc : σ.comp (IntermediateField.inclusion (adjoinParams_le_adjoinParams_sup K u a)) = τ := AlgHom.ext hσ1
  have hsgσ : HasSameLeadingTerms (adjoinParams (K ⊔ k⟮u⟯) a).val σ := by
    refine hasSameLeadingTerms_of_isGaussTuple_of_eq_on_tuple (adjoinParams_le_adjoinParams_sup K u a) (generator_mem_adjoinParams_sup K u a) (adjoinParams_sup_le_sup_adjoin K u a) hu (fun _ => rfl) ?_
      fun i => (hσ2 i).symm
    rw [hσc]; exact hsgτ
  have hσK : ∀ x : K, σ (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a)
      (IntermediateField.inclusion (le_sup_adjoin_simple u) x)) = Q x := fun x => by
    rw [← hτ1, ← hσ1]; rfl
  refine ⟨σ, fun x => ?_, fun i => ?_, hσ3, hsgσ⟩
  · have hspec : IsShiftFixingAdjoined Ch j (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val
        (σ.comp (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a))) s := by
      have e1 : (σ.comp (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a))).comp
          (IntermediateField.inclusion (le_sup_adjoin_simple u)) = Q := AlgHom.ext hσK
      refine ⟨?_, ?_⟩
      · rw [e1]; exact hA.1.1
      · exact (hσ2 0)
    have := eq_shiftAction_of_isShiftFixingAdjoined H isIsometricPoint_val hs hspec
    exact congrArg (fun φ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ => φ x) this
  · have : σ ⟨a i, param_mem_adjoinParams_sup K u a i⟩ = τ ⟨a i, param_mem_adjoinParams K a i⟩ := hσ1 ⟨a i, param_mem_adjoinParams K a i⟩
    rw [this, hτ2]

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
