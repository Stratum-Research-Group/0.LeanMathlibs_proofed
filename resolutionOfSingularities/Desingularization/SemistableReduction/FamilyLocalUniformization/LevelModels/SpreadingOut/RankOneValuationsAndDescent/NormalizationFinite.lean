import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationIntegrality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem normalizationFinite_of_normalizationIsFG {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite vk := by
  intro K _ _ A hFG hFr
  classical
  have hint : ∀ x : K, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ↔ IsIntegral A x := fun x => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.memNormalizeIffIsIntegral k vk K A x
  have hAN : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A := fun a ha => (hint a).mpr (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  have hNfg : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A).FG := h K A hFG hFr
  refine ⟨⟨hNfg, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hFr x
    exact ⟨a, hAN ha, b, hAN hb, hb0, hx⟩
  · intro x hx
    refine (hint x).mpr ?_
    letI : Algebra A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := (Subalgebra.inclusion hAN).toAlgebra
    haveI : IsScalarTower A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.IsIntegral A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := ⟨fun y => by
      have hy := (hint y).mp y.2
      exact (isIntegral_algebraMap_iff (A := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) (B := K)).mp hy⟩
    exact isIntegral_trans x hx
  · obtain ⟨t, ht⟩ := hNfg
    have hti : ∀ x ∈ (t : Set K), IsIntegral A x := fun x hx =>
      (hint x).mp (ht ▸ Algebra.subset_adjoin hx)
    obtain ⟨T, hT⟩ := fg_adjoin_of_finite t.finite_toSet hti
    refine ⟨(T : Set K), T.finite_toSet, ?_⟩
    show (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A : Set K) = (Submodule.span A (T : Set K) : Set K)
    rw [hT]
    ext x
    constructor
    · intro hx
      rw [← ht] at hx
      show x ∈ Algebra.adjoin A (t : Set K)
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact Algebra.subset_adjoin hy
      | algebraMap c => exact (Algebra.adjoin A (t : Set K)).algebraMap_mem (algebraMap vk.integer A c)
      | add y z _ _ hy hz => exact add_mem hy hz
      | mul y z _ _ hy hz => exact mul_mem hy hz
    · intro hx
      have hx' : x ∈ Algebra.adjoin A (t : Set K) := hx
      induction hx' using Algebra.adjoin_induction with
      | mem y hy => exact ht ▸ Algebra.subset_adjoin hy
      | algebraMap c => exact hAN c.2
      | add y z _ _ hy hz => exact add_mem (hy (by assumption)) (hz (by assumption))
      | mul y z _ _ hy hz => exact mul_mem (hy (by assumption)) (hz (by assumption))

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
