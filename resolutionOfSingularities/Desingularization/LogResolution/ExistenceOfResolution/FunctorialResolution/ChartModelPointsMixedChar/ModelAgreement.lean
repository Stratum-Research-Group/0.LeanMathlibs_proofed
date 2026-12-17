import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.DominatedPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelAgreement
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientChartEquiv_mk {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (x : χ.S) :
    R.quotientBoundaryMap (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (R.ringEquiv x) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientBoundaryMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.chartEquiv_divisorMonomial {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) :
    R.doubleChart.ι R.doubleChart.πR = R.quotientBoundaryMap (Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i)) := by
  rw [R.doubleChart.hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientChartEquiv_mk]
  congr 1
  rw [map_prod]
  simp_rw [map_pow]
  have ht : ∀ i, R.ringEquiv (χ.C.coord i) = R.doubleChart.C.coord (Fin.cast R.dim_eq.symm i) := by
    intro i
    have := congrArg (fun f => f (MvPolynomial.X i)) R.chartMap_eq
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord, MvPolynomial.rename_X] using this
  have hα : ∀ i, χ.C.α i = R.doubleChart.C.α (Fin.cast R.dim_eq.symm i) := by
    intro i; rw [R.coeff_eq]; simp
  simp_rw [ht, hα]
  exact (Equiv.prod_comp (finCongr R.dim_eq.symm) (fun j => R.doubleChart.C.coord j ^ R.doubleChart.C.α j)).symm

section
variable {W : Scheme.{u}} {V : Scheme.{u}} (ν : W ⟶ V) {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} [IsOpenImmersion χ.c] (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)
  [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartModelAgrees : Prop := ∀ (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (a : R.doubleChart.R) (x : χ.S), R.doubleChart.ι a = R.quotientBoundaryMap (Ideal.Quotient.mk _ x) →
  MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.germ ⊤ w trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ x))) = (a : R.GenericField)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.exists_quotientChartEquiv_eq (a : R.doubleChart.R) : ∃ x : χ.S, R.doubleChart.ι a = R.quotientBoundaryMap (Ideal.Quotient.mk _ x) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (R.doubleChart.ι a)
  refine ⟨R.ringEquiv.symm s, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.quotientChartEquiv_mk, RingEquiv.apply_symm_apply, hs]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.chartRing_mem_point (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartModelAgrees ν R MW) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (a : R.doubleChart.R) : (a : R.GenericField) ∈ MW.point w := by
  obtain ⟨x, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.exists_quotientChartEquiv_eq R a
  rw [← hT w a x hx]
  exact Algebra.subset_adjoin ⟨_, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.chartRing_le_point (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartModelAgrees ν R MW) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) : R.doubleChart.R ≤ MW.point w :=
  fun y hy => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.chartRing_mem_point ν R MW hT w ⟨y, hy⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.pullback_eq_span_uniformizer (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.BlowupChartModelAgrees ν R MW) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R) (hF : R.genericFrame.X = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.R) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π (MW.point w) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (MW.point w) {((R.doubleChart.πR : R.doubleChart.R) : R.GenericField)} := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.isLocalRing_point MW w
  have h9 := hA.2.2.2.2.2.2.2.2.1
  rw [hF] at h9 ⊢
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.pullback_spec_eq_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.chartRing_le_point ν R MW hT w) R.genericFrame.π _ h9

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isUnitIn_germ_iff (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (g : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.stalk w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MW.point w) (MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom g)) ↔ IsUnit g := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isUnitIn_iff_isUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkEquivPoint MW w g)
  rw [isUnit_map_iff] at h
  exact h

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelAgreement
