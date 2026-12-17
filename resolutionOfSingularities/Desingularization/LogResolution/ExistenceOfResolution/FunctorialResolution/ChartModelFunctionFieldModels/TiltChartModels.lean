import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ChartRingToField
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ProperBirationalModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ColumnLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StrictNormalCrossingsOfTilt
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.TiltChartModels
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.exists_tiltChart_model {p : ℕ} [Fact p.Prime] {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    (J K : X.V.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n))
    (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c]
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R) :
    ∃ (_ : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)) (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField),
      ∀ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (b : R.doubleChart.Rb) (x : χ.S), R.doubleChart.ιb b = R.quotientPrimeMap (Ideal.Quotient.mk _ x) →
        MY.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ y trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb x))) =
          (b : R.SpecialField) := by
  obtain ⟨hT, -, -, -, -, hS, -, hAdm⟩ := hC
  obtain ⟨G, hG, hall⟩ := hT.1 tb.Vb (tb.colour χ.C L) Jb hAdm.2.1
  obtain ⟨-, -, hprop, hred, hden, hiso, -⟩ := hall Θ.m
  have : IsDomain (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) := hS.1
  have : IsDomain (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)})) := hS.1
  have : Nonempty tb.Vb.X := ⟨tb.e.inv.base (genericPoint _)⟩
  have : IsIntegral tb.Vb.X := isIntegral_of_isOpenImmersion tb.e.hom
  let ξ : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S) := ⟨⊥, Ideal.isPrime_bot⟩
  have hid : tb.e.hom.base (tb.e.inv.base (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from ξ)) = (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from ξ) := by
    rw [← Scheme.Hom.comp_apply, tb.e.inv_hom_id]
    rfl
  have hmem : tb.e.inv.base (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from ξ) ∈ (G : Set tb.Vb.X) := by
    rw [hG, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro n hn
    have h1 : tb.e.hom.base (tb.e.inv.base (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from ξ)) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L n := hn
    rw [hid] at h1
    obtain ⟨l, -, hl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_tiltColumnLocus_iff X χ L n ξ).1 h1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord_ne_zero hS l ((Ideal.mem_bot).1 hl)
  have hU : Dense (G : Set tb.Vb.X) := G.isOpen.dense ⟨_, hmem⟩
  have := tb.Vb.lft
  have := tb.Vb.separated
  obtain ⟨hI, M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.exists_model_of_proper_birational (k := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) (K := R.SpecialField) (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))
    (tb.e.inv ≫ tb.Vb.s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField R.doubleChart.Rb R.doubleChart.ιb hA.2.1 R.quotientPrimeMap) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_injective R.doubleChart.Rb R.doubleChart.ιb hA.2.1 R.quotientPrimeMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.quotientModPChartEquiv_bijective R))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_fractions R.doubleChart.Rb R.doubleChart.ιb hA.2.1 R.quotientPrimeMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.quotientModPChartEquiv_bijective R) hA.2.2.2.2.2.1.2.1)
    (fun f g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.ringHom_ext_primeField p f g) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb) G hU hiso hden tb.e
  refine ⟨hI, M, fun y b x h => ?_⟩
  have key := hM y (Ideal.Quotient.mk _ x)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_eq_of_eq R.doubleChart.Rb R.doubleChart.ιb hA.2.1 R.quotientPrimeMap b _ h] at key
  rw [← key]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.TiltChartModels
