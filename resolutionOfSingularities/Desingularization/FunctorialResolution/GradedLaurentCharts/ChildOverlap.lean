import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapChildren
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapSpanLift
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChildOverlap
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.nodeOverlap_children : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeOverlapStep.{u} := by
  intro k _ A _ _ _ r hkA Sj IW pw _ CI Dom cidx Dset N N' D hD hN hN' hO F F' hF hF'
  refine ⟨?_, fun l hl l' hl' => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.nodeOverlap_child hkA hD hN hN' hO hF hF' hl hl'⟩
  obtain ⟨⟨c, m, hc, hm, hT⟩, ⟨c', m', hc', hm', hT'⟩, hT0, -⟩ := hO
  have hTT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N.chart c m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N'.chart c' m' := hT.symm.trans hT'
  have hT0a : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N.chart c m) : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => single 0 x) '' (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants) : Set (FractionRing A)) := by
    show ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) :
      Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _
    rw [← hT]
    exact hT0
  have hT0b : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N'.chart c' m') : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => single 0 x) '' (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants) : Set (FractionRing A)) := by
    show ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m'})) :
      Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _
    rw [← hT']
    exact hT0
  refine le_antisymm ?_ ?_
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.span_squaredNorms_eq_of_monomialInverted_eq hN.2.2.1 hN'.2.2.1 hN'.2.1 (fun x hx => Algebra.subset_adjoin (Or.inr hx)) hc hm hc' hm' hTT
      hT0b hF hF'
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.span_squaredNorms_eq_of_monomialInverted_eq hN'.2.2.1 hN.2.2.1 hN.2.1 (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hc' hm' hc hm hTT.symm
      hT0a hF' hF

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChildOverlap
