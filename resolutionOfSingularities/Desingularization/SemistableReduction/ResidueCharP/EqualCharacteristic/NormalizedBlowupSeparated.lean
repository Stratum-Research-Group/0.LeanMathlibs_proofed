import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupSeparatedModification
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupAffineCharts
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupSeparated
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isSeparatedVariety_normalizedBlowup (hb : SpecLocalizationProperties vk) (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hnf : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) (hni : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationGradingInvariant vk K) (hg : GradedSubalgebraProperties vk)
    {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) :
    IsSeparatedVariety (normalizedBlowup W J) ∧ IsModification (normalizedBlowup W J) W ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
    ∀ {j : ℕ} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts (normalizedBlowup W J) := by
  refine ⟨⟨?_, ?_⟩, ⟨fun R' ⟨R, hR, _, _, _, _, _, _, hd⟩ => ⟨R, hR, hd⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hs, hsne, hch, hWe⟩ := hW.1
    have hsub : ∀ A ∈ s, spec A ⊆ W := fun A hA x hx => by rw [hWe]; exact Set.mem_biUnion hA hx
    choose! S hS using fun A hA => hJ A (hch A hA) (hsub A hA)
    refine ⟨{B | ∃ A ∈ s, ∃ t ∈ S A, t ≠ 0 ∧ B = normalizedBlowupChart A (S A) t}, ?_, ?_, ?_, ?_⟩
    · refine (hs.biUnion fun A hA => (hS A hA).1.image (normalizedBlowupChart A (S A))).subset ?_
      rintro _ ⟨A, hA, t, ht, -, rfl⟩
      exact Set.mem_biUnion hA ⟨t, ht, rfl⟩
    · obtain ⟨A, hA⟩ := hsne
      obtain ⟨t, ht, ht0⟩ := (hS A hA).2.2.1
      exact ⟨_, A, hA, t, ht, ht0, rfl⟩
    · rintro _ ⟨A, hA, t, -, -, rfl⟩
      exact (isAffineChart_normalizedBlowupChart hnf hni hg (hch A hA) (hS A hA).1).1
    · ext R'; constructor
      · intro h
        obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := id h
        rw [hWe] at hR
        obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
        obtain ⟨t, ht, ht0, h1⟩ := exists_mem_spec_normalizedBlowupChart_of_mem hb hv hW (hsub A hA) (hS A hA).2.2.2 h ((le_of_mem_spec hRA).trans hd.1)
        exact Set.mem_iUnion₂.2 ⟨_, ⟨A, hA, t, ht, ht0, rfl⟩, h1⟩
      · intro h
        obtain ⟨B, ⟨A, hA, t, ht, ht0, rfl⟩, h1⟩ := Set.mem_iUnion₂.1 h
        exact (mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb (hsub A hA) (hS A hA).2.2.2 ht ht0 h1).1
  · intro R₁ h₁ R₂ h₂ O hO hd₁ hd₂
    obtain ⟨R, hR, -, -, -, -, -, -, hR₁⟩ := id h₁
    obtain ⟨R', hR', -, -, -, -, -, -, hR₂⟩ := id h₂
    have e : R = R' := hW.2 R hR R' hR' O hO (dominates_trans hR₁ hd₁) (dominates_trans hR₂ hd₂)
    subst e
    obtain ⟨-, -, T, -, -, hT⟩ := hi.at_pt (isOpenSubspace_self hv hW) hJ hR
    obtain ⟨s₁, hs₁, hs10, k₁⟩ := (mem_normalizedBlowup_le_iff_of_eq_span hb hv hi hW hJ hR hT).1 ⟨h₁, hR₁.1⟩
    obtain ⟨s₂, hs₂, hs20, k₂⟩ := (mem_normalizedBlowup_le_iff_of_eq_span hb hv hi hW hJ hR hT).1 ⟨h₂, hR₂.1⟩
    have k₁' := mem_spec_normalizedBlowupChart_of_dominates_common hb hs₁ hs₂ k₁ k₂ hd₁ hd₂ hs10 hs20
    have hOl : IsLocalSubalgebra O := (hb.val hO).1
    exact (hb.centre hOl ((le_of_mem_spec k₂).trans hd₂.1)).unique ⟨k₁', hd₁⟩ ⟨k₂, hd₂⟩
  · rintro O hO ⟨R, hR, hd⟩
    obtain ⟨hOl, hOn, hOp⟩ := hb.val hO
    obtain ⟨-, -, T, hTf, ⟨f, hfT, -⟩, hT⟩ := hi.at_pt (isOpenSubspace_self hv hW) hJ hR
    obtain ⟨g, -, hg⟩ := hOp T hTf ⟨f, hfT⟩
    exact exists_dominated_mem_normalizedBlowup_of_span_singleton hb hv hi hW hJ hR hOl hOn hd ⟨g, by rw [hT, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.span_span_of_le hd.1]; exact hg⟩
  · rintro R' ⟨R, hR, j, hj, hj0, N, rfl, hN, hd⟩
    have hloc : IsLocalSubalgebra R' := (hb.spec_iff.1 hN).1
    refine ⟨j, Set.Subset.antisymm ?_ ?_⟩
    · unfold pullback span
      intro x hx
      refine Submodule.span_le.2 ?_ hx
      rintro y ⟨R₀, hR₀, hd₀, hy⟩
      have e : R₀ = R := hv.dom_eq hW hR₀ hR hloc hd₀ hd
      subst e
      have : y / j ∈ R' := le_of_mem_spec hN (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)))
      exact Submodule.mem_span_singleton.2 ⟨⟨y / j, this⟩, by show y / j * j = y; exact div_mul_cancel₀ y hj0⟩
    · unfold pullback span
      intro x hx
      exact Submodule.span_mono (Set.singleton_subset_iff.2
        (show j ∈ {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ J R} from ⟨R, hR, hd, hj⟩)) hx
  · intro j G hGW hGJ R' h
    obtain ⟨s, -, hch, hWe⟩ := hv.inv_cover hW hGW
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := id h
    have hR' := hR
    rw [hWe] at hR'
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
    have hsub : spec A ⊆ W := fun x hx => by rw [hWe]; exact Set.mem_biUnion hA hx
    obtain ⟨S, hSf, hgen, hhom, -, -⟩ := hi.inv_fin hJ hGJ (hch A hA).1 (hch A hA).2 hsub
    obtain ⟨t, ht, ht0, h1⟩ := exists_mem_spec_normalizedBlowupChart_of_mem hb hv hW hsub hgen.2 h ((le_of_mem_spec hRA).trans hd.1)
    have hc := isAffineChart_normalizedBlowupChart hnf hni hg (s := t) (hch A hA).1 hSf
    exact ⟨normalizedBlowupChart A S t, hc.1, hc.2 G (hch A hA).2 hhom (hhom t ht), h1,
      fun R'' h'' => (mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb hsub hgen.2 ht ht0 h'').1⟩

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupSeparated
