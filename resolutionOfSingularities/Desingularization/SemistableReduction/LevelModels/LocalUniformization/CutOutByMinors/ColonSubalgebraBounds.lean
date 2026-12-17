import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoordinatesOfCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_one_add_X {Z : Subalgebra vk.integer K} : HasCoeffsIn (Z : Set K) (1 + X () : MvPowerSeries Unit K) := by
  classical
  intro d
  rw [map_add, coeff_one, coeff_X]
  apply Z.add_mem
  · split_ifs
    · exact Z.one_mem
    · exact Z.zero_mem
  · split_ifs
    · exact Z.one_mem
    · exact Z.zero_mem

theorem forall_map_mem_of_monomial_mul_mem {T Z : Subalgebra vk.integer K'} (i : K →ₐ[k] K') {η : SeminormPoint vk K} (C : FramedSemistableRing η) (X Y : Set K)
    (hX : ∀ s ∈ X, i s ∈ T) (hden : ∀ f ∈ Y, ∃ b ∈ X, C.IsMonomial b ∧ f * b ∈ X) (hu : ∀ b, C.IsMonomial b → IsUnitIn Z (i b))
    (hinv : ∀ f ∈ T, IsUnitIn Z f → f⁻¹ ∈ T) : ∀ f ∈ Y, i f ∈ T := by
  intro f hf
  obtain ⟨b, hb, hbm, hfb⟩ := hden f hf
  have hb0 : i b ≠ 0 := (hu b hbm).2.1
  have e : i f = i (f * b) * (i b)⁻¹ := by
    rw [map_mul, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
  rw [e]
  exact T.mul_mem (hX _ hfb) (hinv _ (hX b hb) (hu b hbm))

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
