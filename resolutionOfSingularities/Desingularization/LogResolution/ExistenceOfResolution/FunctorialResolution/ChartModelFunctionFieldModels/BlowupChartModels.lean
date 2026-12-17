import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ChartRingToField
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.ProperBirationalModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.AffineGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.TiltsOfStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.BlowupChartModels
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.isIso_restrict_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U V : Y.Opens) (h : IsIso (f ∣_ V)) :
    IsIso ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)) := by
  have h2 : IsIso (f ∣_ (U ⊓ V)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalIdealOffSupport.isIso_restrict_of_le f inf_le_right h
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = U ⊓ V := by simp [Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq f e)).mpr h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.dense_preimage_restrict {Y : Scheme.{u}} (U V : Y.Opens) (h : Dense (V : Set Y)) :
    Dense ((U.ι ⁻¹ᵁ V : U.toScheme.Opens) : Set U.toScheme) :=
  h.preimage U.2.isOpenMap_subtype_val

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.pullbackToChart_eq_restrict {p : ℕ} [Fact p.Prime] {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ = (ν ∣_ χ.c.opensRange) ≫ χ.c.isoOpensRange.inv := by
  rw [← cancel_mono χ.c, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, morphismRestrict_ι]
  exact IsOpenImmersion.lift_fac _ _ _

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.exists_blowupChart_model {p : ℕ} [Fact p.Prime] {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    (J K : X.V.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n))
    (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c]
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R) :
    ∃ (_ : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)) (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField),
      ∀ (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (a : R.doubleChart.R) (x : χ.S), R.doubleChart.ι a = R.quotientBoundaryMap (Ideal.Quotient.mk _ x) →
        MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.germ ⊤ w trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ x))) = (a : R.GenericField) := by
  obtain ⟨-, -, -, hWin, hN, hS, -, -⟩ := hC
  obtain ⟨hsep, hlft, hqc, -, -, -, hnd, -⟩ := X.crs
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have hP : IsProper ν := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hN
  have hdπ : Dense ((X.π.support : Set X.V)ᶜ) :=
    interior_eq_empty_iff_dense_compl.mp (X.π.support.isClosed.isNowhereDense_iff.mp hnd)
  have hdK : Dense ((K.support : Set X.V)ᶜ) := hdπ.mono (Set.compl_subset_compl.2 hWin.2.1)
  obtain ⟨V', hV'i, hV'd, hV'p, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup hN hdK
  obtain ⟨-, -, -, -, -, -, hNorm, -⟩ := hN
  have : ∀ x : W, _root_.IsReduced (W.presheaf.stalk x) := fun x => by
    have := (hNorm x).1
    infer_instance
  have : IsReduced W := isReduced_of_isReduced_stalk W
  have : IsReduced (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) := isReduced_of_isOpenImmersion (ν ⁻¹ᵁ χ.c.opensRange).ι
  have : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) := hS.2.1
  have : IsDomain (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) := hS.2.1
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.dense_preimage_restrict χ.c.opensRange V' hV'd
  have hi := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.isIso_restrict_restrict ν χ.c.opensRange V' hV'i
  have hpre : Dense (((ν ∣_ χ.c.opensRange) ⁻¹ᵁ (χ.c.opensRange.ι ⁻¹ᵁ V') : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).Opens) :
      Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)) := by
    rw [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.dense_preimage_restrict _ _ hV'p
  obtain ⟨hI, M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.exists_model_of_proper_birational (k := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (K := R.GenericField) (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))
    (χ.c ≫ X.str) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField R.doubleChart.R R.doubleChart.ι hA.1 R.quotientBoundaryMap) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_injective R.doubleChart.R R.doubleChart.ι hA.1 R.quotientBoundaryMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.quotientChartEquiv_bijective R))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_fractions R.doubleChart.R R.doubleChart.ι hA.1 R.quotientBoundaryMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.quotientChartEquiv_bijective R) hA.2.2.2.1.2.1)
    (fun f g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.ringHom_ext_intLocalization p f g) (ν ∣_ χ.c.opensRange) _ hU hi hpre χ.c.isoOpensRange.symm
  refine ⟨hI, M, fun w a x h => ?_⟩
  have key := hM w (Ideal.Quotient.mk _ x)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.chartRingToField_eq_of_eq R.doubleChart.R R.doubleChart.ι hA.1 R.quotientBoundaryMap a _ h] at key
  rw [← key, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.pullbackToChart_eq_restrict]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelFunctionFieldModels.BlowupChartModels
