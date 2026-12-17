import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupMembership
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupSeparated
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isAffineChart_normalizedBlowupChart (hnf : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) (hni : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationGradingInvariant vk K) (hg : GradedSubalgebraProperties vk) {A : Subalgebra vk.integer K} {S : Set K} {s : K}
    (hA : IsAffineChart A) (hS : S.Finite) : IsAffineChart (normalizedBlowupChart A S s) ∧ ∀ {j : ℕ} (G : TorusGrading vk K j), G.IsHomogeneousSubalgebra A →
      (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G s → G.IsHomogeneousSubalgebra (normalizedBlowupChart A S s) := by
  have hfg := adjoin_div_fg s hA.1 hS
  have hfr : IsFractionSubalgebra (Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / s) '' S)) :=
    isFractionSubalgebra_mono (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hA.2.1
  refine ⟨(hnf hfg hfr).1, fun G hGA hGS hGs => hni (hg.adjoin hGA ?_) hfg hfr⟩
  rintro _ ⟨f, hf, rfl⟩
  exact isHomogeneous_div (hGS f hf) hGs

theorem normalizedBlowup_of_isOpenSubspace (hb : SpecLocalizationProperties vk) (hv : VarietyProperties vk) (hnf : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) (hni : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationGradingInvariant vk K) (hg : GradedSubalgebraProperties vk)
    {W V : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) (hV : IsOpenSubspace V W) :
    normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} ∧ IsOpenSubspace (normalizedBlowup V J) (normalizedBlowup W J) := by
  have e : normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} := by
    ext R'; constructor
    · rintro ⟨R, hRV, j, hj, hj0, N, hN, h1, h2⟩
      exact ⟨⟨R, hV.1 hRV, j, hj, hj0, N, hN, h1, h2⟩, R, hRV, h2⟩
    · rintro ⟨⟨R₀, hR₀, j, hj, hj0, N, hN, h1, h2⟩, R, hRV, hd⟩
      have e : R = R₀ := hv.dom_eq hW (hV.1 hRV) hR₀ (hb.spec_iff.1 h1).1 hd h2
      subst e
      exact ⟨R, hRV, j, hj, hj0, N, hN, h1, h2⟩
  refine ⟨e, ?_, ?_⟩
  · intro R' h; rw [e] at h; exact h.1
  · intro R' h
    have h0 := h
    rw [e] at h0
    obtain ⟨hW', R, hRV, hd⟩ := h0
    obtain ⟨A, hA, hRA, hAV⟩ := hV.2 R hRV
    obtain ⟨S, hSf, -, -, hS⟩ := hJ A hA (hAV.trans hV.1)
    obtain ⟨s, hs, hs0, h1⟩ := exists_mem_spec_normalizedBlowupChart_of_mem hb hv hW (hAV.trans hV.1) hS hW' ((le_of_mem_spec hRA).trans hd.1)
    exact ⟨normalizedBlowupChart A S s, (isAffineChart_normalizedBlowupChart hnf hni hg hA hSf).1, h1, fun R'' h'' => (mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb hAV hS hs hs0 h'').1⟩

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupSeparated
