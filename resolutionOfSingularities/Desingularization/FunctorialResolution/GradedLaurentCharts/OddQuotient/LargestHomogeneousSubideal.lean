import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.GradedRing
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

attribute [local instance 2000] LinearOrder.toDecidableEq

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (P : Ideal R) : Ideal R :=
  let _ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.gradedRing hR
  (Ideal.homogeneousCore (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R) P).toIdeal

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_isPrime (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {P : Ideal R} (hP : P.IsPrime) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR P).IsPrime := by
  let _ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.gradedRing hR
  show (Ideal.homogeneousCore (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R) P).toIdeal.IsPrime
  exact Ideal.IsPrime.homogeneousCore (𝒜 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R) hP

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_le (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (P : Ideal R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR P ≤ P := by
  let _ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.gradedRing hR
  exact Ideal.toIdeal_homogeneousCore_le _ _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_largestHomogeneousSubideal (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {P : Ideal R} {x : R} {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m)
    (hxP : x ∈ P) : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR P := by
  let _ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.gradedRing hR
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨toLex m, hx⟩ hxP

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousIdeal_largestHomogeneousSubideal (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (P : Ideal R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR P) := by
  let _ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.gradedRing hR
  intro f hf n h
  have := (Ideal.homogeneousCore (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneousComponent R) P).isHomogeneous (toLex n) hf
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.decompose_apply_eq_component hR f (toLex n), ofLex_toLex] at this
  exact this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.exists_homogeneous_prime_comap_eq (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)) [hP0p : P0.IsPrime]
    (hP0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) P0) :
    ∃ P : Ideal R, P.IsPrime ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P ∧ P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0 := by
  obtain ⟨P', hP', hc⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R).toRingHom) P0).1
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.comap_map_zeroPartInclusion hR P0)
  refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR P', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_isPrime hR hP', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousIdeal_largestHomogeneousSubideal hR P', le_antisymm ?_ ?_⟩
  · rw [← hc]; exact Ideal.comap_mono (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_le hR P')
  · intro a ha
    have h0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded (D := D) hR
    rw [Ideal.mem_comap, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent h0 a, map_sum]
    refine Ideal.sum_mem _ fun n _ => ?_
    apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_largestHomogeneousSubideal hR (m := n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n _)
    have : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent h0 n a ∈ P0 := hP0 a ha n _
    rw [← hc] at this
    exact this

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
