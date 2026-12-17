import Desingularization.SemistableReduction.SncBlowups.ChartLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_one_add_X {Z : Subalgebra k K} : HasCoeffsIn (Z : Set K) (1 + X () : MvPowerSeries Unit K) := by
  classical
  intro d
  rw [map_add, coeff_one, coeff_X]
  refine Z.add_mem ?_ ?_
  · split_ifs
    · exact Z.one_mem
    · exact Z.zero_mem
  · split_ifs
    · exact Z.one_mem
    · exact Z.zero_mem

theorem map_mem_of_mul_isMonomial_mem {T Z : Subalgebra k K'} (i : K →ₐ[k] K') {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (X Y : Set K)
    (hX : ∀ s ∈ X, i s ∈ T) (hden : ∀ f ∈ Y, ∃ b ∈ X, C.IsMonomial b ∧ f * b ∈ X) (hu : ∀ b, C.IsMonomial b → Desingularization.LogRegularModels.IsUnitIn Z (i b))
    (hinv : ∀ f ∈ T, Desingularization.LogRegularModels.IsUnitIn Z f → f⁻¹ ∈ T) : ∀ f ∈ Y, i f ∈ T := by
  intro f hf
  obtain ⟨b, hb, hbm, hfb⟩ := hden f hf
  have hb0 : i b ≠ 0 := (hu b hbm).2.1
  have e : i f = i (f * b) * (i b)⁻¹ := by
    rw [map_mul, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
  rw [e]
  exact T.mul_mem (hX _ hfb) (hinv _ (hX b hb) (hu b hbm))

end Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
