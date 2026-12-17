import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ContractedSpan
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.IdealOfSet
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_eq_comap (J : Ideal R) (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hS : ∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S ↔ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R x ∈ J) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) S = J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet]
  have : {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R | (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S} = (J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)) := by
    ext x; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_comap]; exact hS x
  rw [this, Ideal.span_eq]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_contraction (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R G) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) := by
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_eq_comap _ _ fun x => ?_
  constructor
  · rintro ⟨-, h, hx⟩; exact hx
  · intro hx; exact ⟨x.2, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R x).2, hx⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_divisorContraction (cπ : K) (nπ : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) := by
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.idealOfSet_eq_comap _ _ fun x => ?_
  constructor
  · rintro ⟨-, h, hx⟩; exact hx
  · intro hx; exact ⟨x.2, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R x).2, hx⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_of_comap_inclusion_le (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {P : Ideal R} [hPp : P.IsPrime]
    (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)} (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0) {J : Ideal R}
    (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) (h : J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) ≤ P0) : J ≤ P := by
  intro x hx
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_iff_subalgebraComponent_mem hR hP]
  intro q
  set y := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR q x
  have hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) q := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component q _
  have hyJ : y ∈ J := hJ _ hx q _
  have hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((y * y * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D)) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (q + q + (-(q D)) • mτ) :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_mul_tauPower ht (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hy hy) _
  have hD : (q + q + (-(q D)) • mτ) D = 0 := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.add_smul_weightTwo_apply ht]; simp only [Pi.add_apply]; ring
  have hv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.liftToZeroPart _ hw hD ∈ J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) := by
    rw [Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_liftToZeroPart]; exact J.mul_mem_right _ (J.mul_mem_left _ hyJ)
  have hvP := h hv
  rw [← hc, Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_liftToZeroPart] at hvP
  have : y * y * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (q D) ∈ P := P.mul_mem_right _ hvP
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower] at this
  exact (hPp.mem_or_mem this).elim id id

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.IdealOfSet
