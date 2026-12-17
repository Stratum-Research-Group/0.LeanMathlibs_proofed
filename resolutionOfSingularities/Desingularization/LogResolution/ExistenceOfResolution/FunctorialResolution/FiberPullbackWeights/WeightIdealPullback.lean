import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CodimensionAlongMorphisms.CodimensionEquality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.FlatOfRegularStrict
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackOfWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.GradedHomConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatDescentOfIdealEquality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullbackOfJets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.WeightIdealPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.comap_le_weight_ideal {X Y : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (f : Y ⟶ X) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f) (l : ℤ)
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} (hI : gX.IsWeightIdeal l I) (hI' : gY.IsWeightIdeal l I') : I.comap f ≤ I' := by
  choose U' hU' U hU hyU hle using hf.1
  refine Scheme.IdealSheafData.le_of_iSup_eq_top U' ?_ fun y => ?_
  · rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hyU y⟩
  · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image I f (U y) (U' y) (hle y) _ (hI _ (hU y)), hI' _ (hU' y)]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Ideal.subset_span (hf.2 _ (hU y) _ (hU' y) (hle y) l s hs)

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.weight_ideals_pullback (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.PullbackIsGradedHom.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.IdealsLeComapPullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.WeightIdealsCommuteWithPullback.{u} p := by
  intro Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT h hh hY hsq hY2 l hl
  have hHom := hH Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT h hh hY hsq hY2
  have hGe := hG Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT h hh hY hsq hY2 hHom l hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hW, -⟩ := hD
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hW', -⟩ := hD'
  exact le_antisymm hGe
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.comap_le_weight_ideal D.gY D'.gY hY hHom (l : ℤ) (hW l) (hW' l))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.fiber_pullback (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p) (hKU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p) (hJP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsRootedSetupPullback.{u} p) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p)
    (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.PullbackIsGradedHom.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.IdealsLeComapPullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FiberIdealsCommuteWithPullback.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.fiber_pullback_of_weight_pullback hTP hKU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.pullback_integral_closure_of_jet_pullback p hJP) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CodimensionAlongMorphisms.codim_eq_along_morphism p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_eq_of_flat_descent p) hRS
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.fiber_flat_of_regular_strict p hRS) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.weight_ideals_pullback hH hG)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.fiber_pullback_of_weights (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p) (hKU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p) (hJP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsRootedSetupPullback.{u} p)
    (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.WeightIdealsCommuteWithPullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FiberIdealsCommuteWithPullback.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.fiber_pullback_of_weight_pullback hTP hKU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.pullback_integral_closure_of_jet_pullback p hJP) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CodimensionAlongMorphisms.codim_eq_along_morphism p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_eq_of_flat_descent p) hRS
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberFlatness.fiber_flat_of_regular_strict p hRS) hW

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.WeightIdealPullback
