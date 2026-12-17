import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartCoordinateStrictTransform
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartInclusionMaps
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformSets
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealLocalization
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.StrictSpanComparison
universe u

set_option synthInstance.maxHeartbeats 400000

section

open AddMonoidAlgebra IsLocalRing

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {J : Ideal R} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_le_comap_of_strictTransform_le (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)))
    (hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) c n G) ≤ Q) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G ≤ Q.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chartInclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (J := J) (c := c) (n := n))) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, Ideal.span_le]
  intro x hx
  have hmem : (⟨x, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (hGR hx)⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n) c n G) :=
    Ideal.subset_span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.subset_strictTransformSet (fun z hz => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.le_idealBlowupChart (hGR hz)) hx)
  exact hle hmem

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet_singleton (C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hzC : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ C) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C {single n c} = Ideal.span {(⟨single n c, hzC⟩ : C)} := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.map_le_maximalIdeal_of_le (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)) [Q.IsPrime] {I : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealBlowupChart R J c n)} (h : I ≤ Q) :
    I.map (algebraMap _ (Localization.AtPrime Q)) ≤ maximalIdeal _ := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_mono h

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.StrictSpanComparison
