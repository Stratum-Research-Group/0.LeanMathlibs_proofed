import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.Specialization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImageSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRingSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypothesesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialAdjoinNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialAdjoinNormalizationSupplement
open scoped BigOperators TensorProduct
section
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (t : Fin l → K'ˣ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeToricChart (hk : IsDomain k) (hn : IsNoetherianRing k) (hp0 : (p : k) ≠ 0) (hpm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p)
    (hQ'T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q') (hα' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0)) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FlatHypothesesOfEtaleHypotheses k) (hLI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.LaurentMonomialsLinearIndependent.{u})
    (ht : AlgebraicIndependent K (fun i => (t i : K'))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t)) Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) (Fin.append α 0) where
  toric := hQ'T
  αint := hα'
  c := T.c
  y := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coordsInExtension T K'
  S := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartRing T hQ
  σ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval T hQ t
  G := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing T hQ T.G
  range := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.range_baseChangeChartEval T hQ t
  σconst := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_toricConst T hQ t
  σmono := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_toricMonomial T hQ t
  σy := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.baseChangeChartEval_X T hQ t
  ker := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.ker_specialization_eq_span T hQ t hk hn hp0 hpm hQ'T hα' hE hLI ht
  Gint := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.toBaseChangeChartRing_interiorTerm_mem_span T hQ hα'
end

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialAdjoinNormalizationSupplement
