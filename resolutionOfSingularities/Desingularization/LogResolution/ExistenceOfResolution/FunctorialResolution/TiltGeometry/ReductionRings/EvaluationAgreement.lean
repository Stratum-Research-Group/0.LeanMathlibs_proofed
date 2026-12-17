import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceOnNaturalCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.EvaluationAway
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.LocalizedRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.ResidueEvaluations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift.UnitPolynomialLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AugmentationIdealQuotientSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.EvaluationAgreement
open MvPolynomial CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_separated_ideal {K : Type u} [CommRing K] [Algebra.FiniteType ℤ K] {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ϖ : O} (hϖ0 : ϖ ≠ 0) (F1 F2 : K →+* O ⧸ Ideal.span {ϖ})
    (hd : ∀ k, ∃ d : O, Vp.v d < 1 ∧ F1 k - F2 k = Ideal.Quotient.mk _ d) :
    ∃ I : Ideal (O ⧸ Ideal.span {ϖ}), (⨅ i, I ^ i = ⊥) ∧ ∀ k, F1 k - F2 k ∈ I := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ K).FG)
  choose d hd1 hd2 using hd
  set r : ℝ≥0 := (s.sup fun g => Vp.v (d g)) ⊔ (1 / 2 : ℝ≥0) with hrdef
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) le_sup_right
  have hr1 : r < 1 := by
    refine sup_lt_iff.2 ⟨?_, by norm_num⟩
    exact (Finset.sup_lt_iff (by norm_num)).2 (fun g _ => hd1 g)
  obtain ⟨c, hc⟩ := Vp.exists_val r hr0 hr1.le
  set I := Ideal.span {(Ideal.Quotient.mk (Ideal.span {ϖ}) c)} with hIdef
  refine ⟨I, ?_, ?_⟩
  · have hpos : 0 < Vp.v ϖ := by
      rcases (zero_le : (0 : ℝ≥0) ≤ Vp.v ϖ).lt_or_eq with h | h
      · exact h
      · exact absurd (Vp.eq_zero ϖ h.symm) hϖ0
    obtain ⟨M, hM⟩ := NNReal.exists_pow_lt_of_lt_one hpos (hc ▸ hr1)
    have hIM : I ^ M = ⊥ := by
      rw [hIdef, Ideal.span_singleton_pow, ← map_pow, Ideal.span_singleton_eq_bot]
      refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ?_)
      exact Vp.dvd_of_le _ _ (by rw [map_pow]; exact hM.le)
    exact eq_bot_iff.2 ((iInf_le _ M).trans hIM.le)
  · have hgen : ∀ g ∈ s, F1 g - F2 g ∈ I := by
      intro g hg
      rw [hd2 g]
      refine Ideal.mem_span_singleton.2 (map_dvd _ (Vp.dvd_of_le _ _ ?_))
      rw [hc]
      exact le_sup_of_le_left (Finset.le_sup (f := fun g => Vp.v (d g)) hg)
    intro k
    have hk : k ∈ Algebra.adjoin ℤ (s : Set K) := by rw [hs]; trivial
    induction hk using Algebra.adjoin_induction with
    | mem x hx => exact hgen x hx
    | algebraMap r =>
      rw [algebraMap_int_eq, eq_intCast, map_intCast, map_intCast, sub_self]
      exact I.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact I.add_mem hx hy
    | mul x y _ _ hx hy =>
      have e : F1 (x * y) - F2 (x * y) = F1 x * (F1 y - F2 y) + F2 y * (F1 x - F2 x) := by
        rw [map_mul, map_mul]; ring
      rw [e]
      exact I.add_mem (I.mul_mem_left _ hy) (I.mul_mem_left _ hx)

variable {n nB l : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {Bl : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ}
  {G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p Bl N S₁} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift G) (Jd : Localization.Away L.denominator)
  {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (σ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.pushoutRing L Jd →+* O) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval_comp_coordinates : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval L Jd σ).comp C.τ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondEval L Jd σ).comp C.τ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact (eq_intCast ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval L Jd σ).comp (C.τ.comp MvPolynomial.C)) r).trans
      (eq_intCast ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondEval L Jd σ).comp (C.τ.comp MvPolynomial.C)) r).symm
  · intro k
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval L Jd σ (C.coord k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondEval L Jd σ (C.coord k)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap_chart_coordinate]
    show Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.constantEval L Jd σ (L.coordinates k)) = _
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAway_reductionMap, (L.coordinates_spec k).1]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_span_p_eq_zero (F : S →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.boundaryValue L Jd σ}) : ∀ a ∈ Ideal.span {((p : ℕ) : S)}, F a = 0 := by
  intro a ha
  rw [← RingHom.mem_ker]
  refine (Ideal.span_le.2 ?_) ha
  rintro _ rfl
  show F ((p : ℕ) : S) = 0
  rw [map_natCast, ← map_natCast (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.boundaryValue L Jd σ})), CharP.cast_eq_zero, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval_eq_secondEval (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (hβ : ∀ i, Vp.v (σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.coordinate L Jd i)) < 1)
    (hk : ∀ k, Vp.v (σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap L Jd k) - σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd k)) < 1) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (σ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd)))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval L Jd σ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondEval L Jd σ := by
  haveI : IsLocalRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isLocalRing Vp
  have h1 : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.boundaryValue L Jd σ) < 1 := hT.2
  let F1K : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.boundaryValue L Jd σ} := Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval L Jd σ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_span_p_eq_zero L Jd σ _)
  let F2K : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p →+* O ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.boundaryValue L Jd σ} := Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondEval L Jd σ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_span_p_eq_zero L Jd σ _)
  have hFT := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.intCast_finiteType (p := p) tb
  have e : Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) = algebraMap ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) := RingHom.ext_int _ _
  rw [e] at hFT
  haveI hFT' : Algebra.FiniteType ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) := RingHom.finiteType_algebraMap.1 hFT
  have hd : ∀ k, ∃ d : O, Vp.v d < 1 ∧ F1K k - F2K k = Ideal.Quotient.mk _ d := by
    intro k
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective k
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval L Jd σ s - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondEval L Jd σ s)
    refine ⟨d, ?_, hd.symm⟩
    have hr := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toResidueField L Jd σ Vp h1) hd
    rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toResidueField_firstEval L Jd σ Vp h1 hk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toResidueField_secondEval L Jd σ Vp h1 hβ, sub_self, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.toResidueField_mk,
      Ideal.Quotient.eq_zero_iff_mem] at hr
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.mem_maximalIdeal_iff_valuation_lt_one Vp _).1 hr
  obtain ⟨I, hI, hmem⟩ := @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_separated_ideal p _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) _ hFT' O _ _ _ Vp _ hT.1 F1K F2K hd
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.ringHom_ext_of_formallyEtale_of_sub_mem C.τ C.etale I hI _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval_comp_coordinates L Jd σ)
    (fun s => hmem (Ideal.Quotient.mk _ s))

end

section

open AlgebraicGeometry CategoryTheory

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.tiltRead_of_reductionRing {p : ℕ} [Fact p.Prime] {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p D.chart.S) (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift D.deformation) (Jd : Localization.Away L.denominator)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (σ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.pushoutRing L Jd →+* O)
    (hβ : ∀ i, Vp.v (σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.coordinate L Jd i)) < 1) (hk : ∀ k, Vp.v (σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap L Jd k) - σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd k)) < 1)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (σ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd)))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.IsTiltReading D Vp (σ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd)) (fun i => σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.coordinate L Jd i)) (σ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap L Jd)) := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAway L Jd σ, fun s => ?_, fun i => ?_, fun s => ?_, fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_unit_read L Jd σ i hi⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAway_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalPolynomial, MvPolynomial.eval₂Hom_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.reductionEval_mk]
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAway_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalPolynomial, MvPolynomial.eval₂Hom_X']
  · have := congrArg (fun φ => φ s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstEval_eq_secondEval L Jd σ Vp tb hβ hk hT)
    exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.EvaluationAgreement
