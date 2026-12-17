import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelProperties
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationIntegrality
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem normalizationFinite_of_normalization_fg {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K]
    (h : ∀ A : Subalgebra vk.integer K, A.FG → Desingularization.SemistableReduction.LevelSubrings.FractionFieldEq A → (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A).FG) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K := by
  intro A hFG hFr
  classical
  have hint : ∀ x : K, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A ↔ IsIntegral A x := fun x => Desingularization.SemistableReduction.LevelSubrings.memNormalizeIffIsIntegral k vk K A x
  have hAN : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A := fun a ha => (hint a).mpr (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  have hNfg : (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A).FG := h A hFG hFr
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

theorem normalizationFinite_of_formOver {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K]
    (M : FunctionFieldFormOver g B K) (hR : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite M.valuation M.FormField :=
  normalizationFinite_of_normalization_fg M.valuation M.FormField fun A hA hF => fgNormalizationOfForm kk g B K M A hR hA hF

theorem normalizationFiniteAtForm : NormalizationFiniteAtForm.{u} := fun kk _ g K _ _ M hR => normalizationFinite_of_formOver g g.E₀ K M hR

end Desingularization.SemistableReduction.LevelIdeals
