import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ChartCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.TiltMorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ZeroLocusAndClosedPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltNormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.CoordinateShifts
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_maximalIdeal_iff_valuation_lt_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsLocalRing O]
    (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ V.v x < 1 :=
  (IsLocalRing.mem_maximalIdeal x).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.mem_nonunits_iff_v_lt_one V x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.exists_small_coordinate_shift {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τ τ' : S →+* O) (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ ≠ 0)
    (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ τ' : ℝ) < V.v (∏ l, τ (C.coord l) ^ γ l)) :
    ∃ c : Fin n → O, (∀ i, V.v (c i) < 1) ∧ ∀ i, τ' (C.coord i) = τ (C.coord i) + τ (C.logCoordOrOne i * ∏ l, C.coord l ^ γ l) * c i := by
  rw [NNReal.coe_lt_coe] at hd
  have key : ∀ i, ∃ c : O, V.v c < 1 ∧ τ' (C.coord i) = τ (C.coord i) + τ (C.logCoordOrOne i * ∏ l, C.coord l ^ γ l) * c := by
    intro i
    have hn : 0 < V.v (τ (C.logCoordOrOne i)) := pos_iff_ne_zero.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.valuation_ne_zero V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartUnit_ne_zero C V τ h0 i))
    have hle : V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logCoordOrOne i)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ τ' :=
      Finset.le_sup (f := fun i => V.v (τ' (C.coord i) - τ (C.coord i)) / V.v (τ (C.logCoordOrOne i))) (Finset.mem_univ i)
    have e : V.v (τ (C.logCoordOrOne i * ∏ l, C.coord l ^ γ l)) = V.v (∏ l, τ (C.coord l) ^ γ l) * V.v (τ (C.logCoordOrOne i)) := by
      simp only [map_mul, map_prod, map_pow]
      ring
    have hlt : V.v (τ' (C.coord i) - τ (C.coord i)) < V.v (τ (C.logCoordOrOne i * ∏ l, C.coord l ^ γ l)) := by
      rw [e, ← div_lt_iff₀ hn]
      exact lt_of_le_of_lt hle hd
    obtain ⟨c, hc⟩ := V.dvd_of_le _ _ hlt.le
    refine ⟨c, ?_, by rw [← hc]; ring⟩
    by_contra hge
    rw [not_lt] at hge
    have : V.v (τ (C.logCoordOrOne i * ∏ l, C.coord l ^ γ l)) ≤ V.v (τ' (C.coord i) - τ (C.coord i)) := by
      rw [hc, map_mul V.v]
      exact le_mul_of_one_le_right' hge
    exact absurd hlt (not_lt.2 this)
  choose c hc1 hc2 using key
  exact ⟨c, hc1, hc2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.quotient_monomial_mul_eq {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) {O : Type u} [CommRing O]
    (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S →+* O) :
    τ (Ideal.Quotient.mk _ ((∏ i, C.coord i ^ C.α i) * ∏ l, C.coord l ^ γ l)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ) (∏ l, C.coord l ^ γ l) := by
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ) ((∏ i, C.coord i ^ C.α i) * ∏ l, C.coord l ^ γ l) = _
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod]
  simp only [map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.quotient_monomial_eq {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {O : Type u} [CommRing O] (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S →+* O) :
    τ (Ideal.Quotient.mk _ (∏ i, C.coord i ^ C.α i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ) := by
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ) (∏ i, C.coord i ^ C.α i) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod]
  simp only [map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tilt_pair : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltPairThroughVariety.{u} p := by
  intro s n S _ C hdom γ _hγ tb L hL O _ _ _ Vp _hAC _hSF τb τb' hτ _hτ' hSC hdB
  haveI : IsLocalRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isLocalRing Vp
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) := hdom
  obtain ⟨c, hc1, hc2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.exists_small_coordinate_shift C γ Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') hτ.1 hdB
  have hcm : ∀ i, c i ∈ IsLocalRing.maximalIdeal O := fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_maximalIdeal_iff_valuation_lt_one Vp _).2 (hc1 i)
  have hrel : ∀ i, τb' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) =
      τb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) + τb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.scaledMonomialInt C.xs γ i))) * c i := by
    intro i
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_scaledMonomial]
    exact hc2 i
  obtain ⟨ρB, hρa, hρb, hρc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.exists_tiltPairRing_hom C γ τb τb' c hcm hrel
  have hρa' : ∀ k, ρB.hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom k) = τb k := fun k => by
    have := congrArg (fun φ => φ.hom k) hρa
    simpa using this
  have hρb' : ∀ k, ρB.hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ).hom k) = τb' k := fun k => by
    have := congrArg (fun φ => φ.hom k) hρb
    simpa using this
  set f0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S := Ideal.Quotient.mk _ ((∏ i, C.coord i ^ C.α i) * ∏ l, C.coord l ^ γ l) with hf0def
  have hg0 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (∏ l, C.coord l ^ γ l) ≠ 0 := by
    intro h
    have e : (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (C.coord l) ^ γ l) = 0 := by
      rw [← h, map_prod]
      simp only [map_pow]
    rw [e, map_zero, NNReal.coe_zero] at hdB
    exact absurd hdB (not_lt.2 (NNReal.coe_nonneg _))
  have hf0 : f0 ≠ 0 := by
    intro h
    have h1 : τb f0 = 0 := by rw [h, map_zero]
    rw [hf0def, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.quotient_monomial_mul_eq] at h1
    exact (mul_ne_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.valuation_ne_zero Vp hτ.1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.valuation_ne_zero Vp hg0)) (by rw [← map_mul, h1, map_zero])
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isReduced_tiltPairRing C γ tb
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairVariety C γ tb, Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ) ≫ tb.e.inv, Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ) ≫ tb.e.inv,
    Spec.map ρB, (Spec.map ρB).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O), PrimeSpectrum.zeroLocus {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom f0},
    (by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_spec_firstTiltHom C γ tb
      exact (inferInstance : Smooth (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ) ≫ tb.e.inv))),
    (by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_spec_secondTiltHom C γ tb
      exact (inferInstance : Smooth (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ) ≫ tb.e.inv))),
    Category.assoc _ _ _, (Category.assoc _ _ _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.spec_secondTiltHom_comp_structureMap_eq C γ tb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.preimage_colour_firstTiltHom_eq_secondTiltHom C γ tb L hL, ?_, ?_, ?_,
    PrimeSpectrum.isClosed_zeroLocus _,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isNowhereDense_zeroLocus_of_flat _ (RingHom.Smooth.flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_firstTiltHom C γ tb)) f0 hf0, ?_⟩
  · show Spec.map ρB ≫ Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ) ≫ tb.e.inv = Spec.map (CommRingCat.ofHom τb) ≫ tb.e.inv
    rw [← Category.assoc, ← Spec.map_comp, hρa]
  · show Spec.map ρB ≫ Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ) ≫ tb.e.inv = Spec.map (CommRingCat.ofHom τb') ≫ tb.e.inv
    rw [← Category.assoc, ← Spec.map_comp, hρb]
  · intro x hx
    rw [show x = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O from PrimeSpectrum.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.asIdeal_eq_maximalIdeal_of_isClosed x hx)]
    rfl
  intro O₁ _ _ _ V₁ _ _ σ hσ hZ τ₁ τ₂ hσa hσb
  haveI : IsLocalRing O₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isLocalRing V₁
  set σB := Spec.preimage σ with hσBdef
  have hσ' : Spec.map σB = σ := Spec.map_preimage σ
  have ha1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ ≫ σB = CommRingCat.ofHom τ₁ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hσ']
    exact (cancel_mono tb.e.inv).1 ((Category.assoc _ _ _).trans (hσa.trans rfl))
  have hb1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ ≫ σB = CommRingCat.ofHom τ₂ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hσ']
    exact (cancel_mono tb.e.inv).1 ((Category.assoc _ _ _).trans (hσb.trans rfl))
  have hτ1 : ∀ k, σB.hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom k) = τ₁ k := fun k => by
    have := congrArg (fun φ => φ.hom k) ha1
    simpa using this
  have hτ2 : ∀ k, σB.hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ).hom k) = τ₂ k := fun k => by
    have := congrArg (fun φ => φ.hom k) hb1
    simpa using this
  have hcen : ∀ y, ρB.hom y ∈ IsLocalRing.maximalIdeal O → σB.hom y ∈ IsLocalRing.maximalIdeal O₁ := by
    intro y hy
    have e := hσ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.closedPoint O₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isClosed_closedPoint O₁)
    rw [← hσ'] at e
    have e2 := congrArg PrimeSpectrum.asIdeal e
    change Ideal.comap σB.hom (IsLocalRing.maximalIdeal O₁) = Ideal.comap ρB.hom (IsLocalRing.maximalIdeal O) at e2
    have hy' : y ∈ Ideal.comap ρB.hom (IsLocalRing.maximalIdeal O) := hy
    rw [← e2] at hy'
    exact hy'
  obtain ⟨x, hx⟩ := hZ
  have hne : τ₁ f0 ≠ 0 := by
    intro h0
    apply hx
    rw [← hσ']
    refine (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 ?_)
    show σB.hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom f0) ∈ x.asIdeal
    rw [hτ1, h0]
    exact zero_mem _
  rw [hf0def, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.quotient_monomial_mul_eq] at hne
  have h0' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) ≠ 0 := left_ne_zero_of_mul hne
  have hg' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) (∏ l, C.coord l ^ γ l) ≠ 0 := right_ne_zero_of_mul hne
  have hv1 : V₁.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁)) < 1 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.quotient_monomial_eq, ← hτ1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_maximalIdeal_iff_valuation_lt_one V₁]
    refine hcen _ ?_
    rw [hρa', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.quotient_monomial_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_maximalIdeal_iff_valuation_lt_one Vp]
    exact hτ.2
  have hcσ : ∀ i, V₁.v (σB.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord (p := p) C γ i)) < 1 := fun i =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_maximalIdeal_iff_valuation_lt_one V₁ _).1 (hcen _ (by rw [hρc]; exact hcm i))
  have hrel' : ∀ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₂) (C.coord i) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) (C.coord i) +
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) (C.logCoordOrOne i * ∏ l, C.coord l ^ γ l) * σB.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord (p := p) C γ i) := by
    intro i
    have := congrArg σB.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom_chartCoordHom_X (p := p) C γ i)
    rw [map_add, map_mul, hτ1, hτ1, hτ2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_scaledMonomial] at this
    exact this
  have hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₂) := by
    intro s0
    have := hcen ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ).hom (Ideal.Quotient.mk _ s0) - (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom (Ideal.Quotient.mk _ s0))
      (by rw [map_sub, hρa', hρb', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_maximalIdeal_iff_valuation_lt_one Vp]; exact hSC s0)
    rw [map_sub, hτ1, hτ2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_maximalIdeal_iff_valuation_lt_one V₁] at this
    exact this
  obtain ⟨h1, h2, h3⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isTiltPoint_of_mem_ball C γ V₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τ₂) (fun i => σB.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord (p := p) C γ i)) hcσ
    hrel' h0' hv1 hg'
  exact ⟨h1, h2, hsc, h3⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.CoordinateShifts
