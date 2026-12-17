import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.PrincipalIdealProducts
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealModification
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_eq_span_singleton_of_mem_integralClosureIdeal (hB : SpecLocalizationProperties vk) (hC : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) {R : Subalgebra vk.integer K} (hL : IsLocalSubalgebra R) {X : Set K} {g : K}
    (h1 : X ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}) (h2 : g ∈ GlobalPrincipalization.integralClosureIdeal R X) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R X = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g} := by
  by_cases hg : g ∈ Submodule.span R X
  · unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    congr 1
    apply le_antisymm
    · rw [span_le]
      exact h1
    · rw [span_le, Set.singleton_subset_iff]
      exact hg
  · exfalso
    have hx : ∀ x ∈ X, ∃ r ∈ nonunitsIn R, x = g * r := by
      intro x hx
      obtain ⟨r, hr⟩ := mem_span_singleton.1 (h1 hx)
      refine ⟨r, ⟨r.2, fun hu => hg ?_⟩, ?_⟩
      · have hm : (⟨(r : K)⁻¹, hu.2.2⟩ : R) • x ∈ Submodule.span R X := smul_mem _ _ (subset_span hx)
        have e : (⟨(r : K)⁻¹, hu.2.2⟩ : R) • x = g := by
          rw [← hr, Subalgebra.smul_def, Subalgebra.smul_def]
          show (r : K)⁻¹ * ((r : K) * g) = g
          rw [inv_mul_cancel_left₀ hu.2.1]
        rw [e] at hm
        exact hm
      · rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_comm]
    obtain ⟨O, hO, dO⟩ := hB.val_ex hL
    have hOL := (hB.val hO).1
    have hgO : g ∈ Submodule.span O X := (hC.val_dom hL).1 h2 O hO dO
    have key : ∀ y ∈ Submodule.span O X, ∃ n ∈ nonunitsIn O, y = g * n := by
      intro y hy
      induction hy using span_induction with
      | mem x hx' =>
        obtain ⟨r, hr, e⟩ := hx x hx'
        exact ⟨r, dO.2 hr, e⟩
      | zero => exact ⟨0, ⟨zero_mem _, fun hu => hu.2.1 rfl⟩, (mul_zero g).symm⟩
      | add x y _ _ a b =>
        obtain ⟨n1, h1, e1⟩ := a
        obtain ⟨n2, h2, e2⟩ := b
        exact ⟨n1 + n2, add_mem_nonunitsIn hB hOL h1 h2, by rw [e1, e2, mul_add]⟩
      | smul o x _ a =>
        obtain ⟨n, hn, e⟩ := a
        refine ⟨o * n, mul_mem_nonunitsIn hB hOL o.2 hn, ?_⟩
        rw [Subalgebra.smul_def, e]
        ring
    obtain ⟨n, hn, e⟩ := key g hgO
    have g0 : g ≠ 0 := fun h => hg (by rw [h]; exact zero_mem _)
    have n1 : n = 1 := mul_left_cancel₀ g0 (e.symm.trans (mul_one g).symm)
    rw [n1] at hn
    exact one_not_mem_nonunitsIn hn

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupPrincipal
