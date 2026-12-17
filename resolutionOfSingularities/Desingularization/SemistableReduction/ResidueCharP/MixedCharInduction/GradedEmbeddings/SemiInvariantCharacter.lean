import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SemiInvariantMoves
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationFamily
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField pointsOverValuation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily hiding param_mem_of_adjoinParams_le exists_move_apply_eq_mul_of_isSemiInvariant gaussPointFamily normAbsoluteValue
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] {K : IntermediateField k (OfResidueField κ)} {N : ℕ}
  {a : Fin N → OfResidueField κ}

theorem exists_character_of_isSemiInvariant (E : IntermediateField k (OfResidueField κ))
    (hE : (E : Set (OfResidueField κ)) = henselization (normValuation (OfResidueField κ)) (adjoinParams K a)) (hKE : adjoinParams K a ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinParams K a, ‖x - c‖ < ε)
    (hG : IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1) (Φ : ParameterFamily K a) {f : K} (hs : Φ.IsSemiInvariant (f : OfResidueField κ)) :
    ∃ χ : (Fin N → OfResidueField κ) → OfResidueField κ, ∀ Q ∈ pointsOver k κ (normAbsoluteValue K), ∀ a' Q',
      (familyOfHenselization E hE hKE hd hG Φ).IsMove true a' Q Q' → Q' f = Q f * χ a' := by
  classical
  obtain ⟨c, hc, hgc⟩ := hs
  have hcE : c ∈ E := hKE ((le_sup_right : adjoin k (range a) ≤ adjoinParams K a) hc)
  set cE : E := ⟨c, hcE⟩
  set aE : Fin N → E := fun i => ⟨a i, param_mem_of_adjoinParams_le hKE i⟩
  have hcA : cE ∈ adjoin k (range aE) := by
    have h1 : adjoin k (range a) ≤ (adjoin k (range aE)).map E.val := by
      rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨aE i, subset_adjoin k _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := h1 hc
    have : y = cE := Subtype.ext e
    rwa [← this]
  refine ⟨fun a' => if h : ∃ j : E →ₐ[k] OfResidueField κ, ∀ i, j (aE i) = a' i then h.choose cE else 0,
    fun Q _ a' Q' hm => ?_⟩
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hm
  have hex : ∃ j : E →ₐ[k] OfResidueField κ, ∀ i, j (aE i) = a' i := ⟨j, hj3⟩
  show Q' f = Q f * (if h : ∃ j : E →ₐ[k] OfResidueField κ, ∀ i, j (aE i) = a' i then h.choose cE else 0)
  rw [dif_pos hex, hj4]
  have e1 : ((if true then (familyOfHenselization E hE hKE hd hG Φ).Φ else (familyOfHenselization E hE hKE hd hG Φ).Φ.symm)
      ((familyOfHenselization E hE hKE hd hG Φ).ι f)) = (familyOfHenselization E hE hKE hd hG Φ).ι f * cE :=
    Subtype.ext hgc
  rw [e1, map_mul, hj2]
  congr 1
  exact algHom_eq_of_mem_adjoin j hex.choose (by
    rintro _ ⟨i, rfl⟩; exact (hj3 i).trans (hex.choose_spec i).symm) hcA

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselizationFamily
