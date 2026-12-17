import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem integralClosureIdeal_eq_of_idealNorm_eq (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hVT : ValuativeTest vk) (hN : NormalizedBlowupProperties vk)
    (hN2 : NormalizedBlowupUniversalProperty vk) (hPt : ValuationPointProperties vk) {W A : ModelSpace vk K} {I J : IdealSheaf vk K} (hW : F.IsAdmissibleBlowup W) (hA : IsOpenSubspace A W)
    (hIi : IsCoherentIdealSheaf A I) (hJi : IsCoherentIdealSheaf A J) (hn : ∀ w ∈ F.tube A, idealNorm A I w = idealNorm A J w) :
    (∀ R ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R)) ∧ normalizedBlowup A I = normalizedBlowup A J := by
  rcases A.eq_empty_or_nonempty with he | hne
  · subst he
    refine ⟨fun R hR => hR.elim, ?_⟩
    ext R
    simp [normalizedBlowup]
  obtain ⟨J0, hJ0, rfl⟩ := hW
  have Av := hV.openVar K A _ (normalizedBlowup_isSeparatedVariety_and_isModification hB hV hI hN hN2 hJ0).1 hA hne
  have key : ∀ {I J : IdealSheaf vk K}, IsCoherentIdealSheaf A I → IsCoherentIdealSheaf A J → (∀ w ∈ F.tube A, idealNorm A I w ≤ idealNorm A J w) →
      ∀ R ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I R) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) := by
    intro I J hIi hJi hle R hR f hf
    obtain ⟨TI, tIf, tIs, ⟨a, ha, a0⟩, eI⟩ := exists_finite_span_eq (isOpenSubspace_self_of_isSeparatedVariety Av) hIi hR
    obtain ⟨TJ, tJf, tJs, ⟨b, hb, b0⟩, eJ⟩ := exists_finite_span_eq (isOpenSubspace_self_of_isSeparatedVariety Av) hJi hR
    have pt := isPoint_of_isSeparatedVariety Av hR
    rw [eI, (hIc.span (R := R) (I := TI)).2.1] at hf
    rw [eJ, (hIc.span (R := R) (I := TJ)).2.1]
    refine (hVT.test pt tJf ⟨b, hb, b0⟩).2 fun w wt c => ?_
    obtain ⟨g, hg, hgv⟩ := (hVT.test pt tIf ⟨a, ha, a0⟩).1 hf w wt c
    have tw : w ∈ F.tube A :=
      ⟨by rw [wt]; exact hV.top F.var, by rw [wt]; exact one_mem_apply_top hV F.var F.idl, R, hR, c⟩
    have h1 := (hPt.norm Av hR c tIf ⟨a, ha⟩ tIs eI).2 g (by rw [eI]; exact subset_span hg)
    obtain ⟨⟨g', hg', e'⟩, -⟩ := hPt.norm Av hR c tJf ⟨b, hb⟩ tJs eJ
    exact ⟨g', hg', hgv.trans (h1.trans ((hle w tw).trans e'.le))⟩
  have ic : ∀ R ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) := fun R hR =>
    (key hIi hJi (fun w hw => (hn w hw).le) R hR).antisymm
      (key hJi hIi (fun w hw => (hn w hw).ge) R hR)
  exact ⟨ic, hN2.icl Av hIi hJi ic⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
