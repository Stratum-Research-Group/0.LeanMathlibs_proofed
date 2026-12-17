import Desingularization.SemistableReduction.GoodModels.NormalizedBlowupModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.NormalizationChart
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.NormalizedBlowups.ChartSections

theorem normalModel_eq_space : NormalizedBlowupEqNormalizationBlowup.{u} := by
  intro k _ vk _ K _ _ W J _ _
  ext R'
  constructor
  · rintro ⟨R, hRW, j, hj, j0, N, rfl, hR'N, hdom⟩
    set B := Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' J R) with hB
    have hL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R' := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR'N).1
    have hBR' : B ≤ R' := (le_normalization B).trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR'N)
    obtain ⟨R'', ⟨hR''B, hdom'⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hL hBR'
    have hRB : R ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hB'' : B ≤ R'' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR''B
    refine ⟨R'', ⟨R, hRW, j, hj, j0, hR''B, ?_⟩, ?_, hdom'⟩
    · exact ⟨hRB.trans hB'', fun f hf =>
        ⟨hB'' (hRB hf.1), fun hu => (hdom.2 hf).2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hdom'.1 hu)⟩⟩
    · refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.2 ⟨hL, fun x hx => mem_of_isIntegral_of_mem_spec_normalization hR'N (isIntegral_of_le hdom'.1 (mem_normalization_iff.1 hx)),
        fun x hx => ?_⟩
      obtain ⟨a, ha, b, hb, hu, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR'N).2.2 x hx
      exact ⟨a, normalization_mono hB'' ha, b, normalization_mono hB'' hb, hu, rfl⟩
  · rintro ⟨R'', ⟨R, hRW, j, hj, j0, hR''B, hd1⟩, hR', hd2⟩
    refine ⟨R, hRW, j, hj, j0, _, rfl, ?_, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hd2 hd1⟩
    have hBR'' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR''B
    obtain ⟨hL, hle, hloc⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR'
    refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.2 ⟨hL, (normalization_mono hBR'').trans hle, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
    obtain ⟨s, hs, su, hsa⟩ := exists_isUnitIn_mul_isIntegral_of_mem_spec hR''B (mem_normalization_iff.1 ha)
    obtain ⟨t, ht, tu, htb⟩ := exists_isUnitIn_mul_isIntegral_of_mem_spec hR''B (mem_normalization_iff.1 hb)
    refine ⟨s * a * t, mul_mem (mem_normalization_iff.2 hsa) (le_normalization _ ht),
      t * b * s, mul_mem (mem_normalization_iff.2 htb) (le_normalization _ hs), ?_, ?_⟩
    · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hd2.1 tu) hu) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hd2.1 su)
    · rw [show s * a * t = a * (s * t) by ring, show t * b * s = b * (s * t) by ring,
        mul_div_mul_right _ _ (mul_ne_zero su.2.1 tu.2.1)]

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
