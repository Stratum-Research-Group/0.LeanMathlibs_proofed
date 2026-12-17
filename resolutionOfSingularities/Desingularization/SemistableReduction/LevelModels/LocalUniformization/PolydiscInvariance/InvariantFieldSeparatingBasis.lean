import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.KernelOfWordEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem invariantFieldSeparatingBasis_of_coeffSpanProperties [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (hA : CoeffSpanProperties vk) : InvariantFieldSeparatingBasis vk := by
  intro K _ _ P η hη hfin
  have hw : ∀ y, 1 < η.v y → η.v y⁻¹ ≤ 1 := by
    intro y hy
    have hR : ∀ z : K, z ∈ η.R := fun z => by rw [hη]; trivial
    by_cases h0 : y = 0
    · subst h0
      have h00 := η.mul 0 (hR 0) 0 (hR 0)
      rw [mul_zero] at h00
      nlinarith [η.nonneg 0]
    · have h1 := η.mul y (hR y) y⁻¹ (hR _)
      rw [mul_inv_cancel₀ h0, η.one] at h1
      have hpos : 0 ≤ η.v y⁻¹ := η.nonneg _
      nlinarith
  obtain ⟨m, e, q, v, hsep, htr, hqf, hqw, hvw, hvi⟩ :=
    InvariantFieldSeparatingBasis.exists_isSeparablyGenerated_invariant_and_algebraicIndependent hA P p (Fact.out) η.v hw
  obtain ⟨l, hl, hli⟩ := InvariantFieldSeparatingBasis.exists_list_algebraicIndependent_expansionOfList hA P v hvi
  exact ⟨m, e, q, v, hsep, htr, fun p hp a => hqf a p hp, hqw, hvw, l, hl, hli⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
