import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.RankOneValuationCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.ValuationNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.AffineValuationTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.ChartValuativeCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.SupremaOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.StrictChartImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.MinorsUnderPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.StratificationOfTowerInvariants
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.FirstTowerValuations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.valuation_jacobian_ideals_eq_kernel_ideals {p : ℕ} [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.RankOneValuationsFromChartPoints.{u} p) (hJG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.JetNormsEqGeneratorNorms.{u} p) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s}
    {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U) (x1 : U.firstOpen.V)
    (U0 : U.firstOpen.V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (M : ℕ) (AA : Matrix (Fin M) (Fin χ.n) Γ(U.firstOpen.V, U0.1))
    (gv : Fin M → Γ(U.firstOpen.V, U0.1)) (τ : Γ(U.firstOpen.V, U0.1)) (Tl : χ.S) (g : Fin M → χ.S)
    (hAD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PinnedChartData.PinnedGenerators Er κ.N U.firstOpen U.firstOpenToBase x1 U0 χ M AA gv τ Tl g)
    (w : Valuation Γ(U.firstOpen.V, U0.1) ℝ≥0) (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsRankOnePoint U0 w) (hZ : ∀ a ∈ U.firstOpen.π.ideal U0, w a < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (Er.c - 1) κ.h AA τ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w (U.Ka.ideal U0) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal (Er.c - 1) κ.h κ.N AA gv τ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w (U.Kb.ideal U0) := by
  have hO := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.isOver_of_twoTowerHypotheses hH
  obtain ⟨-, hOK, -, -, hUp⟩ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hK12, -⟩ := hUp
  have hh : κ.h + 3 ≤ κ.N := hOK.2.2.1
  have hN : 2 ≤ κ.N := by omega
  obtain ⟨O, _, _, _, Vp, hA, hS, χ', j', hc', hU, hpt, hJn⟩ := hR U.firstOpen.V U.firstOpen.str U.firstOpen.π U.firstOpen.B U.firstOpen.crs U0 w hw hZ
  obtain ⟨-, hst, hTl, had, hg, hgen, hP⟩ := hAD
  have hex := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.exists_strict_chart_image_point_of_rank_one_valuation Vp hA hS Er U.firstOpen U.firstOpenToBase hO.2.1 U0 w hw hZ χ' j' hc' hU hpt
  obtain ⟨j, Jg, rr, ss, hc, hI, hUU, hGG, hdec, hAAv, hgv, hτ⟩ := hP O Vp hA hS χ' j' hc' hex hU
  have hKK := hK12.2.2.2.2 O Vp hA hS χ' j' χ j hst hc' hc ⟨Tl, hTl, had⟩ hI
  have hv : ∀ J : Ideal Γ(U.firstOpen.V, U0.1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w J = sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU '' (J : Set Γ(U.firstOpen.V, U0.1))) :=
    fun J => by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm; congr 1; exact Set.image_congr (fun a _ => (hpt a).symm)
  have hKv : ∀ J : U.firstOpen.V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.valuationNorm w (J.ideal U0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' J := fun J => (hJn J).symm
  have hJ := hJG Er.EE Er.I Er.boundaryFunction κ.N κ.h (Er.c - 1) hN hh O Vp hA hS χ j M Jg Tl g rr ss hc hUU hGG hTl had hg hdec
    (fun z hz => by
      obtain ⟨b, e, he⟩ := hgen z hz
      exact ⟨b, 1, e, by rw [map_one]; exact isUnit_one, by rw [one_mul]; exact he⟩)
  have hs : Ideal.span {j' (χ'.C.equation p)} = Ideal.span {j (χ.C.equation p)} := hI.1
  obtain ⟨hadd, hmul, h0, h1, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_ultrametric Vp U0 χ' j' hU hc'.2
  have hτk : ∀ k : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU (τ ^ k) = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j Er.boundaryFunction : ℝ)) ^ k := by
    intro k
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U0 χ' j' hU (w := j Tl ^ k) (by rw [map_pow, hτ, map_pow]) hs,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hc.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_eq_untiltNorm_of_lift Vp χ j Er.boundaryFunction hTl]
    push_cast
    rfl
  have hmin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors (Er.c - 1 + 1) AA = (fun r : NNReal => (r : ℝ)) ''
      {r | ∃ (f : Fin (Er.c - 1 + 1) → Fin M) (k : Fin (Er.c - 1 + 1) → Fin χ.n), StrictMono f ∧ StrictMono k ∧
        r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix f k).det} := by
    have hd : ∀ (f : Fin (Er.c - 1 + 1) → Fin M) (k : Fin (Er.c - 1 + 1) → Fin χ.n),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU (AA.submatrix f k).det =
          Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss).submatrix f k).det := by
      intro f k
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext a b
      simp [hAAv]
    ext r
    constructor
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U0 χ' j' hU (hd f k) hs).symm⟩
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U0 χ' j' hU (hd f k) hs⟩
  have hthS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedMinors (Er.c - 1) AA gv = (fun r : NNReal => (r : ℝ)) ''
      {r | ∃ (f : Fin (Er.c - 1 + 1) → Fin M) (k : Fin (Er.c - 1) → Fin χ.n), StrictMono f ∧ StrictMono k ∧
        r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (Matrix.det (Matrix.of fun a (b : Fin (Er.c - 1 + 1)) =>
          Fin.cases (motive := fun _ => WittVector p O) (j Tl ^ (κ.N - 1) * rr (f a))
            (fun b' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss (f a) (k b')) b))} := by
    have hd : ∀ (f : Fin (Er.c - 1 + 1) → Fin M) (k : Fin (Er.c - 1) → Fin χ.n),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ' j' hU (Matrix.of fun a (b : Fin (Er.c - 1 + 1)) =>
          Fin.cases (motive := fun _ => Γ(U.firstOpen.V, U0.1)) (gv (f a)) (fun b' => AA (f a) (k b')) b).det =
          Ideal.Quotient.mk (Ideal.span {j' (χ'.C.equation p)}) (Matrix.of fun a (b : Fin (Er.c - 1 + 1)) =>
            Fin.cases (motive := fun _ => WittVector p O) (j Tl ^ (κ.N - 1) * rr (f a))
              (fun b' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix χ.C Jg g ss (f a) (k b')) b).det := by
      intro f k
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext a b
      refine Fin.cases ?_ (fun b' => ?_) b
      · simp [hgv]
      · simp [hAAv]
    ext r
    constructor
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U0 χ' j' hU (hd f k) hs).symm⟩
    · rintro ⟨_, ⟨f, k, hf, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, k, hf, hk, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm_eq_untiltNorm Vp U0 χ' j' hU (hd f k) hs⟩
  have hG1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j Er.I Er.boundaryFunction κ.N κ.h (Er.c - 1) : ℝ) =
      sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU '' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (Er.c - 1) κ.h AA τ : Set Γ(U.firstOpen.V, U0.1))) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal
    rw [hJ.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_span _ hadd hmul h0 h1 hz, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_insert _ h0 h1, hmin, ← NNReal.coe_sSup, hτk]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorMinorNorm
    push_cast
    exact max_comm _ _
  have hG2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant Vp χ j Er.I Er.boundaryFunction κ.N κ.h (Er.c - 1) : ℝ) =
      sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU '' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal (Er.c - 1) κ.h κ.N AA gv τ : Set Γ(U.firstOpen.V, U0.1))) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal
    have hJac : sSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointNorm Vp U0 χ' j' hU '' insert (τ ^ (κ.h + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.minors (Er.c - 1 + 1) AA)) =
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χ j Er.I Er.boundaryFunction κ.N κ.h (Er.c - 1) : ℝ) := by
      rw [hG1]
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_span _ hadd hmul h0 h1 hz]
    rw [hJ.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_span _ hadd hmul h0 h1 hz, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_union _ h0 h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sSup_image_mul_left _ hmul h0 h1, hJac, hthS,
      ← NNReal.coe_sSup, hτk]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.generatorBorderedMinorNorm
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [hv, ← hG1, hKv, hKK.1]
  · rw [hv, ← hG2, hKv, hKK.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.valuative_jacobian_eq_on_first_tower_of_chart_points {p : ℕ} [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.RankOneValuationsFromChartPoints.{u} p) (hJG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.JetNormsEqGeneratorNorms.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.ValuativeJacobianEqOnFirstTower.{u} p := by
  intro Tr κ Er U hH x1 U0 χ M AA gv τ Tl g hx1 hxZ hAD R _ _ _ φ
  have hK12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetInvariantIdealPair Er κ.N κ.h (Er.c - 1) U.firstOpen U.firstOpenToBase U.Ka U.Kb := by
    obtain ⟨-, -, -, -, hUp⟩ := hH
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hK12, -⟩ := hUp
    exact hK12
  have hnoeth : IsNoetherianRing Γ(U.firstOpen.V, U0.1) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isNoetherianRing_intLocalization.{u} p
    have : LocallyOfFiniteType U.firstOpen.str := U.firstOpen.crs.2.1
    have : IsLocallyNoetherian U.firstOpen.V := LocallyOfFiniteType.isLocallyNoetherian U.firstOpen.str
    exact IsLocallyNoetherian.component_noetherian (X := U.firstOpen.V) U0
  let gm := (U.firstOpen.V.presheaf.germ U0.1 x1 hx1).hom
  let 𝔭 : Ideal Γ(U.firstOpen.V, U0.1) := (maximalIdeal (U.firstOpen.V.presheaf.stalk x1)).comap gm
  have hπ : U.firstOpen.π.ideal U0 ≤ 𝔭 := by
    intro a ha
    have h := (Scheme.IdealSheafData.mem_support_iff_of_mem hx1).1 hxZ
    rw [Scheme.mem_zeroLocus_iff] at h
    have h2 := h a ha
    rw [Scheme.mem_basicOpen _ _ _ hx1] at h2
    exact (mem_maximalIdeal _).2 h2
  have hK : ∀ (K : U.firstOpen.V.IdealSheafData), (K.support : Set U.firstOpen.V) ⊆ U.firstOpen.π.support →
      ∀ P : Ideal Γ(U.firstOpen.V, U0.1), P.IsPrime → K.ideal U0 ≤ P → U.firstOpen.π.ideal U0 ≤ P := by
    intro K hKs P hP hle
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le U0 ⟨P, hP⟩ U.firstOpen.π).1
      (hKs ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le U0 ⟨P, hP⟩ K).2 hle))
  have hψ : ∀ s ∉ 𝔭, IsUnit ((φ.comp gm) s) := by
    intro s hs
    have : IsUnit (gm s) := by
      by_contra h
      exact hs ((mem_maximalIdeal _).2 h)
    exact this.map φ
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.map_eq_map_of_valuationNorm_eq 𝔭 (U.firstOpen.π.ideal U0) _ _ hπ (hK U.Ka hK12.2.2.1)
      (fun w h1 hs hZ => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.valuation_jacobian_ideals_eq_kernel_ideals hR hJG hH x1 U0 χ M AA gv τ Tl g hAD w ⟨h1, hs⟩ hZ).1) (φ.comp gm) hψ,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationNorm.map_eq_map_of_valuationNorm_eq 𝔭 (U.firstOpen.π.ideal U0) _ _ hπ (hK U.Kb hK12.2.2.2.1)
      (fun w h1 hs hZ => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.valuation_jacobian_ideals_eq_kernel_ideals hR hJG hH x1 U0 χ M AA gv τ Tl g hAD w ⟨h1, hs⟩ hZ).2) (φ.comp gm) hψ⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealPrincipality.FirstTowerValuations
