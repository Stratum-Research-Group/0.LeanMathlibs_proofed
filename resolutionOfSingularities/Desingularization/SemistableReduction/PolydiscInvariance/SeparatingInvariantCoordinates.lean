import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.EvaluationKernel
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k]

theorem existsSeparatingInvariantCoordinates_of_coeffSpanProperties [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (hA : CoeffSpanProperties k) : ExistsSeparatingInvariantCoordinates k := by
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
    ExistsSeparatingInvariantCoordinates.exists_isSeparablyGenerated_invariant_algebraicIndependent hA P p (Fact.out) η.v hw
  obtain ⟨l, hl, hli⟩ := ExistsSeparatingInvariantCoordinates.exists_composeList_algebraicIndependent hA P v hvi
  exact ⟨m, e, q, v, hsep, htr, fun p hp a => hqf a p hp, hqw, hvw, l, hl, hli⟩

end Desingularization.SemistableReduction.CubeTranslations
