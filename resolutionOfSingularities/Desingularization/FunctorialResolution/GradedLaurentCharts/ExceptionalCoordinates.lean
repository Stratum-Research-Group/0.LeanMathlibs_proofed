import Desingularization.FunctorialResolution.GradedLaurentCharts.BlowupDivisors
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddIndices
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ExceptionalCoordinates
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {J : Ideal R} {c : K} {n : Fin r → ℤ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (J : Ideal R) (c : K) (n : Fin r → ℤ)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)) [Q.IsPrime] {d : ℕ} (y : Fin d → R)
    (hOJ : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → y j ∈ J) (j : Fin d) : Localization.AtPrime Q := by
  classical exact if hj : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) then
    algebraMap _ _ (⟨(y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mul_monomialInverse_mem_idealBlowupChart (hOJ j hj)⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) else 0

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter_of_odd (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)) [Q.IsPrime] {d : ℕ} (y : Fin d → R)
    (hOJ : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) → y j ∈ J) {j : Fin d} (hj : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter D R J c n Q y hOJ j = algebraMap _ _ (⟨(y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mul_monomialInverse_mem_idealBlowupChart (hOJ j hj)⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.transformedParameter
  rw [dif_pos hj]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion_eq_div_mul (hc : c ≠ 0) (hzR : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {x : R} (hx : x ∈ J) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n)) x =
      (⟨(x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mul_monomialInverse_mem_idealBlowupChart hx⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) * ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ := by
  apply Subtype.ext
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion_val, MulMemClass.coe_mul]
  rw [mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse_mul_single hc, mul_one]

variable (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)) [Q.IsPrime]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_single_ne_zero (hc : c ≠ 0) (hzR : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q)) :=
    IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
  have h1 : (⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) = 0 := hinj (by rw [h, map_zero])
  have h2 := congrArg Subtype.val h1
  simp only [ZeroMemClass.coe_zero] at h2
  have h3 := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff n) h2
  simp [coeff_single] at h3
  exact hc h3

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_of_mem (hc : c ≠ 0) (hzR : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {x : R} (hx : x ∈ J) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart Q (algebraMap R _ x) =
      algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (Localization.AtPrime Q) ⟨single n c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart hzR⟩ *
        algebraMap _ (Localization.AtPrime Q) (⟨(x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mul_monomialInverse_mem_idealBlowupChart hx⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartLocalizationMap_algebraMap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion_eq_div_mul hc hzR hx, map_mul, mul_comm]

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ExceptionalCoordinates
