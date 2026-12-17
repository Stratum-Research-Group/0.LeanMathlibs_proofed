import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackSquares
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.DataPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.GradedHomConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.WeightIdealPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalizedBlowupUnique
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealPullback.TowerAndJetPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealPullback.center_ideal_pullback_of_normalized_blowup (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentIdealCommutesWithPullback.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.NormalizedBlowupUnique.{u}) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.NormalizedBlowupNoetherian.{u}) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupQuasiCompact.{u})
    (hNS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange.{u}) (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterPullback.{u} p := by
  intro Tr hTr R hR κ δ Mk E E' f D D' hE hE' hf hs hD hD' hG1 hG2
  have hJb := hJ Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD'
  obtain ⟨fF, g, hsq, hg, hgs, hgu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.normalized_blowup_pullback_square hU hNS hf hs hD hD' hJb
  obtain ⟨u, hu, hT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.pullback_parameter_eq_unit_mul hf hsq hg
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_fiber_subscheme E
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_fiber_subscheme E'
  obtain ⟨hN1, -⟩ := hN _ _ D.πb _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNormalizedBlowup_of_descent hD)
  obtain ⟨hN2, -⟩ := hN _ _ D'.πb _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNormalizedBlowup_of_descent hD')
  have hRg : R D'.Fb D'.boundaryFunction = (R D.Fb D.boundaryFunction).comap g :=
    hR.2 D.Fb D'.Fb D.boundaryFunction D'.boundaryFunction g hgs hgu ⟨u, hu, hT⟩ hG1 hG2
  have h1 : ∃ (B : Scheme.{u}) (π : B ⟶ D.Fb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (R D.Fb D.boundaryFunction) := by
    obtain ⟨B, π, hb, -⟩ := (hR.1 D.Fb D.boundaryFunction hG1).2
    exact ⟨B, π, hb⟩
  have h2 : ∃ (B : Scheme.{u}) (π : B ⟶ D'.Fb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (R D'.Fb D'.boundaryFunction) := by
    obtain ⟨B, π, hb, -⟩ := (hR.1 D'.Fb D'.boundaryFunction hG2).2
    exact ⟨B, π, hb⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.outputIdeal
  rw [dif_pos h1, dif_pos h2]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.thickened_ideal_pullback hN hQ hBF Mk R hf hD hJb hsq hg hRg _ (Classical.choose_spec (Classical.choose_spec h1)) _
    (Classical.choose_spec (Classical.choose_spec h2))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealPullback.center_ideal_pullback_of_data_pullback (hData : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentDataCommutesWithPullback.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.NormalizedBlowupUnique.{u}) (hNS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange.{u})
    (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterPullback.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealPullback.center_ideal_pullback_of_normalized_blowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.descent_ideal_comap_of_data_pullback hData _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.descent_maps_quasiCompact) hU _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.normalized_blowup_noetherian _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.blowup_quasiCompact hNS hBF

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealPullback.center_ideal_pullback (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FiberIdealsCommuteWithPullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterPullback.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealPullback.center_ideal_pullback_of_data_pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.descentData_pullback hF) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normalized_blowup_unique
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normalized_blowup_smooth_base_change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealPullback.center_ideal_pullback_of_tower_and_jet_pullback (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p) (hKU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p) (hJP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsRootedSetupPullback.{u} p)
    (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.PullbackIsGradedHom.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.IdealsLeComapPullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterPullback.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealPullback.center_ideal_pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.fiber_pullback hTP hKU hJP hRS hH hG)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterIdealPullback.TowerAndJetPullback
