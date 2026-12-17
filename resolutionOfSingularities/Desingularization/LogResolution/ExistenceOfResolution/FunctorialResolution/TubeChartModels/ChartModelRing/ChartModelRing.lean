import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncCorrespondenceAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] : Scheme.{u} :=
  (ν ⁻¹ᵁ χ.c.opensRange).toScheme

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ ⟶ Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) :=
  IsOpenImmersion.lift χ.c ((ν ⁻¹ᵁ χ.c.opensRange).ι ≫ ν) (by
    rintro _ ⟨x, rfl⟩
    exact x.2)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] (s : χ.S) :
    Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ, ⊤) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimageToSpecialFiber ν χ).appTop ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv (Ideal.Quotient.mk _ s))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (a : χ.S) :
    Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb, ⊤) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}))).inv (Ideal.Quotient.mk _ a))

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) where
  GenericField : Type u
  [fieldGeneric : Field GenericField]
  [algebraGeneric : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) GenericField]
  [faithfulSMul_generic : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) GenericField]
  SpecialField : Type u
  [fieldSpecial : Field SpecialField]
  [algebraSpecial : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) SpecialField]
  [faithfulSMul_special : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) SpecialField]
  frameRank : ℕ
  genericFrame : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) GenericField frameRank
  specialFrame : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) SpecialField frameRank
  reduction : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p
  doubleChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) GenericField (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) SpecialField
  genericGenerators : Finset GenericField
  specialGenerators : Finset SpecialField
  dim_eq : doubleChart.n = χ.n
  ringEquiv : χ.S ≃+* doubleChart.S
  chartMap_eq : ringEquiv.toRingHom.comp χ.C.τ = doubleChart.C.τ.comp (MvPolynomial.rename (Fin.cast dim_eq.symm)).toRingHom
  coeff_eq : ∀ i, doubleChart.C.α i = χ.C.α (Fin.cast dim_eq i)
  chartCoords_eq : doubleChart.C.xs = χ.C.xs.map (finCongr dim_eq.symm).toEmbedding
  generator_eq : ringEquiv χ.C.g = doubleChart.C.g
  equiv_map_boundary : ringEquiv (χ.C.equation p) = doubleChart.C.equation p

attribute [instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.fieldGeneric _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.algebraGeneric _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.faithfulSMul_generic _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.fieldSpecial _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.algebraSpecial _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.faithfulSMul_special

section
variable {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientBoundaryMap : χ.S ⧸ Ideal.span {χ.C.equation p} →+* R.doubleChart.S ⧸ Ideal.span {R.doubleChart.C.equation p} :=
  Ideal.quotientMap _ R.ringEquiv.toRingHom (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show χ.C.equation p ∈ Ideal.comap R.ringEquiv.toRingHom _
    rw [Ideal.mem_comap]
    show R.ringEquiv (χ.C.equation p) ∈ _
    rw [R.equiv_map_boundary]
    exact Ideal.subset_span rfl)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientPrimeMap : χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)} →+* R.doubleChart.S ⧸ Ideal.span {((p : ℕ) : R.doubleChart.S)} :=
  Ideal.quotientMap _ R.ringEquiv.toRingHom (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    show R.ringEquiv ((p : ℕ) : χ.S) ∈ _
    rw [map_natCast]
    exact Ideal.subset_span rfl)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.genericNormalizedBlowup : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.R) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (R.genericGenerators : Set R.GenericField))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.specialNormalizedBlowup : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (R.specialGenerators : Set R.SpecialField))

end

end

section
variable {p : ℕ} [Fact p.Prime] {s : ℕ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) : Prop :=
  Function.Bijective R.doubleChart.ι ∧ Function.Bijective R.doubleChart.ιb ∧ R.doubleChart.algΛ.FiniteType ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R.doubleChart.R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.R ⊆ R.genericFrame.X ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R.doubleChart.Rb ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.Rb ⊆ R.specialFrame.X ∧ Function.Surjective R.reduction ∧
    (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {((R.doubleChart.πR : R.doubleChart.R) : R.GenericField)}) ∧
    (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.specialFrame.X R.specialFrame.π R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {((R.doubleChart.πRb : R.doubleChart.Rb) : R.SpecialField)}) ∧
    (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π) R') ∧ (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.specialFrame.X R.specialFrame.π) R')

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesPoints {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) O], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible Vp R.reduction R.doubleChart ∧ R.doubleChart.IsMatchedWithPolyCondition Vp R.genericGenerators R.specialGenerators

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (K : V.IdealSheafData) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) : Prop :=
  ∃ (eW eY : ℕ) (Kb : tb.Vb.X.IdealSheafData) (tf : R.genericGenerators → R.doubleChart.R) (tbf : R.specialGenerators → R.doubleChart.Rb),
    0 < eW ∧ 0 < eY ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb) Kb ∧
    (Kb.support : Set tb.Vb.X) ⊆ ⋃ m, tb.colour χ.C L m ∧ R.genericFrame.X = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.R ∧ R.specialFrame.X = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.Rb ∧
    (∀ f, ((tf f : R.doubleChart.R) : R.GenericField) = f) ∧ (∀ f, ((tbf f : R.doubleChart.Rb) : R.SpecialField) = f) ∧
    Ideal.span (Set.range fun f => R.doubleChart.ι (tf f)) = Ideal.map R.quotientBoundaryMap (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap χ.c)) ^ eW) ∧
    Ideal.span (Set.range fun f => R.doubleChart.ιb (tbf f)) =
      Ideal.map R.quotientPrimeMap (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Kb.comap tb.e.inv)) ^ eY) ∧
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j K ^ eW = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (tb.point τb) Kb : ℝ) ^ eY

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsModelCompatible (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c]
    (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)
    [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField)
    [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)] (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField) : Prop :=
  (∀ (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (a : R.doubleChart.R) (x : χ.S), R.doubleChart.ι a = R.quotientBoundaryMap (Ideal.Quotient.mk _ x) →
      MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.germ ⊤ w trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ x))) = (a : R.GenericField)) ∧
    ∀ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (b : R.doubleChart.Rb) (x : χ.S), R.doubleChart.ιb b = R.quotientPrimeMap (Ideal.Quotient.mk _ x) →
      MY.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ y trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb x))) =
        (b : R.SpecialField)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsBaseModelPoints {s' : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s') {W : Scheme.{u}} (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) [IsOpenImmersion χ.c]
    (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) : Prop :=
  (∀ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ, MW.point w ∈ R.genericNormalizedBlowup ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π (MW.point w) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (MW.point w) {((R.doubleChart.πR : R.doubleChart.R) : R.GenericField)}) ∧
    ∀ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MW.point w) ((R.doubleChart.πR : R.doubleChart.R) : R.GenericField) ↔
      (ν ⁻¹ᵁ χ.c.opensRange).ι.base w ∉ ((X.π.comap ν).support : Set W))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsTowerModelPoints (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (L : Fin s → Finset (Fin χ.n))
    (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)]
    (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField) : Prop :=
  (∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb, MY.point y ∈ R.specialNormalizedBlowup ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.specialFrame.X R.specialFrame.π (MY.point y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (MY.point y) {((R.doubleChart.πRb : R.doubleChart.Rb) : R.SpecialField)}) ∧
    ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MY.point y) ((R.doubleChart.πRb : R.doubleChart.Rb) : R.SpecialField) ↔ ∀ n, y ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsChartModelDictionary (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c]
    (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ)
    [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField)
    [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)] (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField) : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) O], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
    ∀ (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
      ∀ (_ : IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) (_ : IsLocalRing O)
        (P' : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)
        (ρ' : Spec (CommRingCat.of O) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb),
        P' ≫ (ν ⁻¹ᵁ χ.c.opensRange).ι ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j → ρ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb = tb.point τb →
        ∃ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField), R.doubleChart.Corresponds Vp P τ ∧
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint R.genericNormalizedBlowup P (MW.point (P'.base (IsLocalRing.closedPoint _))) ∧
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint R.specialNormalizedBlowup τ (MY.point (ρ'.base (IsLocalRing.closedPoint O))) ∧
          (∀ g, P.seminorm (MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom g)) =
            _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ.C.equation p)) ((Scheme.stalkClosedPointTo P').hom g)) ∧
          ∀ g, τ.seminorm (MY.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom g)) = Vp.v ((Scheme.stalkClosedPointTo ρ').hom g)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RingTransfer {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) O], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
    ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField) (R₀ : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField)
      (Rb₀ : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField),
      R.doubleChart.Corresponds Vp P τP → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint R.genericNormalizedBlowup P R₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint R.specialNormalizedBlowup τP Rb₀ →
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π) R₀ ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.specialFrame.X R.specialFrame.π) Rb₀) ∧
      ((1 : R.GenericField) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π R₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π) R₀ →
        ∃ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.genericFrame.X R.genericFrame.π R₀)) (Cb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates Rb₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback R.specialFrame.X R.specialFrame.π Rb₀)) (h : C.r = Cb.r),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsSncLogCoordinates C ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsSncLogCoordinates Cb ∧
          ∀ (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (τP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField) (R' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField)
            (Rb' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField), R.doubleChart.Corresponds Vp P' τP' →
            _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint R.genericNormalizedBlowup P' R' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint R.specialNormalizedBlowup τP' Rb' → R₀ ≤ R' →
            ∀ i : Fin C.r, P'.seminorm ((C.e i : R.GenericFieldˣ) : R.GenericField) = τP'.seminorm ((Cb.e (Fin.cast h i) : R.SpecialFieldˣ) : R.SpecialField))

end

section
variable (p : ℕ) [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRingExists : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) →
    ∃ R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible T Θ K χ L tb Jb R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelPolynomial : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) →
    ∀ R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible T Θ K χ L tb Jb R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesPoints R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelModelsExist : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) →
    ∀ R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible T Θ K χ L tb Jb R →
      ∃ (_ : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)) (_ : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb))
        (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsModelCompatible T Θ ν χ L tb Jb R MW MY

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.BaseModelPointsExist : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) →
    ∀ (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)]
      (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible T Θ K χ L tb Jb R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsModelCompatible T Θ ν χ L tb Jb R MW MY →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsBaseModelPoints X ν χ R MW

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.TowerModelPointsExist : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) →
    ∀ (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)]
      (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible T Θ K χ L tb Jb R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsModelCompatible T Θ ν χ L tb Jb R MW MY →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsTowerModelPoints T Θ χ L tb Jb R MY

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelDictionaryExists : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) →
    ∀ (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)]
      (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible T Θ K χ L tb Jb R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsModelCompatible T Θ ν χ L tb Jb R MW MY →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsChartModelDictionary T Θ ν χ L tb Jb R MW MY

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ExistsChartModelRing : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) →
    ∃ (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (_ : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)) (_ : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb))
      (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesPoints R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible T Θ K χ L tb Jb R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsModelCompatible T Θ ν χ L tb Jb R MW MY ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsBaseModelPoints X ν χ R MW ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsTowerModelPoints T Θ χ L tb Jb R MY ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsChartModelDictionary T Θ ν χ L tb Jb R MW MY

end

section
variable {p : ℕ} [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RegularParametersTransferAt {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) {W : Scheme.{u}}
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (w : W) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubeRelationAt Vp T Θ χ L tb Jb ν w y →
  ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w) (r : ℕ)
    (κ : Fin r → Fin m) (b : Fin r → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalk y),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧ ringKrullDim (W.presheaf.stalk w) = m ∧
    Function.Injective κ ∧
    (∀ (i : Fin r) (w' : W) (h : w' ⤳ w), ¬ IsUnit (W.presheaf.stalkSpecializes h (z (κ i))) →
      w' ∈ ((X.π.comap ν).support : Set W)) ∧
    (∃ ι : {n : ℕ // y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n} → Fin r, Function.Injective ι ∧
      ∀ (n : {n : ℕ // y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n}) (y' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (h' : y' ⤳ y),
        y' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerBoundary T Θ χ L tb Jb n.1 ↔ ¬ IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalkSpecializes h' (b (ι n)))) ∧
    ∀ (i : Fin r) (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
      ∀ (_ : IsLocalRing (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) (_ : IsLocalRing O)
        (P' : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ W)
        (ρ' : Spec (CommRingCat.of O) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb),
        P' ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j → ρ' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb = tb.point τb →
        ∀ (h : P'.base (IsLocalRing.closedPoint _) ⤳ w) (h' : ρ'.base (IsLocalRing.closedPoint O) ⤳ y),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ.C.equation p)) ((Scheme.stalkClosedPointTo P').hom (W.presheaf.stalkSpecializes h (z (κ i)))) =
            Vp.v ((Scheme.stalkClosedPointTo ρ').hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.stalkSpecializes h' (b i)))

end

section
variable (p : ℕ) [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.TransferAlongChartModels : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData) [IsOpenImmersion χ.c], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    (∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base) →
    ∀ (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ)] [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)]
      (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R.GenericField) (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible T Θ K χ L tb Jb R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsModelCompatible T Θ ν χ L tb Jb R MW MY →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesPoints R → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsBaseModelPoints X ν χ R MW → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsTowerModelPoints T Θ χ L tb Jb R MY → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsChartModelDictionary T Θ ν χ L tb Jb R MW MY → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RingTransfer R →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RegularParametersTransferAt T Θ X J K ν χ L tb Jb

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.BoundaryPrincipalAtStalks : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J K : X.V.IdealSheafData) (W : Scheme.{u})
    (ν : W ⟶ X.V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb →
    ∀ w ∈ ((X.π.comap ν).support : Set W), ν.base w ∈ Set.range χ.c.base →
      ∃ (d : ℕ) (U : W.affineOpens) (hw : w ∈ U.1) (g : Γ(W, U.1)), 0 < d ∧ IsNoetherianRing Γ(W, U.1) ∧
        W.presheaf.germ U.1 w hw g ∈ nonZeroDivisors (W.presheaf.stalk w) ∧
        Ideal.map (W.presheaf.germ U.1 w hw).hom ((J.comap ν).ideal U ^ d) =
          Ideal.span {W.presheaf.germ U.1 w hw g}

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.PrincipalStalkSpreads : Prop :=
  ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (U : W.affineOpens) (w : W) (hw : w ∈ U.1) (d : ℕ) (g : Γ(W, U.1)),
    IsNoetherianRing Γ(W, U.1) → W.presheaf.germ U.1 w hw g ∈ nonZeroDivisors (W.presheaf.stalk w) →
    Ideal.map (W.presheaf.germ U.1 w hw).hom (I.ideal U ^ d) = Ideal.span {W.presheaf.germ U.1 w hw g} →
    ∃ (U' : W.affineOpens) (g' : Γ(W, U'.1)), w ∈ U'.1 ∧ g' ∈ nonZeroDivisors Γ(W, U'.1) ∧
      I.ideal U' ^ d = Ideal.span {g'}

end

section

section
variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ColoredCoordinates [IsNoetherianRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)
    {ι : Type} (B : ι → Set S) (y : S) (f : Γ(S, ⊤)) (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt S B y →
    (∀ y' : S, (¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point y') (M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y').hom (S.presheaf.germ ⊤ y' trivial f))) ↔ ∃ n, y' ∈ B n)) →
    π (M.point y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (M.point y) {M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom (S.presheaf.germ ⊤ y trivial f))} →
    ∀ C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates (M.point y) (π (M.point y)), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsSncLogCoordinates C →
      ∃ (b : Fin C.r → S.presheaf.stalk y) (ι' : {n : ι // y ∈ B n} → Fin C.r),
        (∀ i, M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom (b i)) = (C.e i : K)) ∧ Function.Injective ι' ∧
        ∀ (n : {n : ι // y ∈ B n}) (y' : S) (h : y' ⤳ y),
          y' ∈ B n.1 ↔ ¬ IsUnit (S.presheaf.stalkSpecializes h (b (ι' n)))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
