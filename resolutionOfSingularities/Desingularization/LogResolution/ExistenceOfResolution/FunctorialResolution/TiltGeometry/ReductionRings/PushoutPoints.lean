import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceOnNaturalCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.LocalizedRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.ReductionMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift.UnitPolynomialLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.PushoutPoints
open MvPolynomial CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.isUnit_of_sub_one_mem [IsLocalRing O] {x : O} (hx : x - 1 ∈ IsLocalRing.maximalIdeal O) : IsUnit x := by
  by_contra h
  have h2 : x ∈ IsLocalRing.maximalIdeal O := h
  have h1 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
    have h3 := Ideal.sub_mem _ h2 hx
    simp at h3
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)

variable {nB : ℕ} {K : Type u} [CommRing K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_sub_map_evalZero_mem_maximalIdeal [IsLocalRing O] (f : MvPolynomial (Fin nB) K) (hf : constantCoeff f = 1) (ρ1 : Localization.Away f →+* O)
    (hb : ∀ i, ρ1 (algebraMap (MvPolynomial (Fin nB) K) _ (X i)) ∈ IsLocalRing.maximalIdeal O) (x : Localization.Away f) :
    ρ1 x - ρ1 (algebraMap (MvPolynomial (Fin nB) K) _ (MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero f hf x))) ∈ IsLocalRing.maximalIdeal O := by
  rw [← map_sub]
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal f ≤ (IsLocalRing.maximalIdeal O).comap ρ1 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hb i
  exact hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.sub_evalAtZero_mem f hf x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_mem_of_mem_variableIdeal (f : MvPolynomial (Fin nB) K) (ρ1 : Localization.Away f →+* O) (I : Ideal O)
    (hb : ∀ i, ρ1 (algebraMap (MvPolynomial (Fin nB) K) _ (X i)) ∈ I) {x : Localization.Away f} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal f) : ρ1 x ∈ I := by
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal f ≤ I.comap ρ1 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hb i
  exact hle hx

section
variable {n nB l : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB] [CommRing S₁]
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {Bl : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {N : ℕ}
  {G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p Bl N S₁} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift G) (Jd : Localization.Away L.denominator)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_pushout_point (hJd : Jd - 1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.variablesIdeal L.denominator) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p →+* O) (β : Fin nB → O)
    (hβ : ∀ i, Vp.v (β i) < 1) :
    ∃ σ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.pushoutRing L Jd →+* O, σ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd) = τb ∧ (∀ i, σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.coordinate L Jd i) = β i) ∧
      ∀ k, Vp.v (σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap L Jd k) - σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd k)) < 1 := by
  classical
  haveI : IsLocalRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isLocalRing Vp
  have hsup : (Finset.univ.sup fun i => Vp.v (β i)) < 1 :=
    (Finset.sup_lt_iff (by exact zero_lt_one)).2 (fun i _ => hβ i)
  obtain ⟨c, hc⟩ := Vp.exists_val (max (Finset.univ.sup fun i => Vp.v (β i)) (1 / 2))
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (max_le hsup.le (by norm_num))
  have hc1 : Vp.v c < 1 := by rw [hc]; exact max_lt hsup (by norm_num)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    have h4 := le_max_right (Finset.univ.sup fun i => Vp.v (β i)) (1 / 2 : NNReal)
    rw [← hc] at h4
    norm_num at h4
  have hβc : ∀ i, β i ∈ Ideal.span {c} := fun i => Ideal.mem_span_singleton.2 (Vp.dvd_of_le (β i) c (by
    rw [hc]; exact le_max_of_le_left (Finset.le_sup (f := fun i => Vp.v (β i)) (Finset.mem_univ i))))
  have hβm : ∀ i, β i ∈ IsLocalRing.maximalIdeal O := fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.mem_maximalIdeal_iff_valuation_lt_one Vp _).2 (hβ i)
  let ρ0 : MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) →+* O := eval₂Hom τb β
  have hunit0 : ∀ q, constantCoeff q = 1 → IsUnit (ρ0 q) := by
    intro q hq
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.isUnit_of_sub_one_mem
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.sub_C_constantCoeff_mem_span_X q
    rw [hq, MvPolynomial.C_1] at h1
    have hle : Ideal.span (Set.range (X : Fin nB → MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p))) ≤
        (IsLocalRing.maximalIdeal O).comap ρ0 := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      show ρ0 (X i) ∈ IsLocalRing.maximalIdeal O
      simpa [ρ0] using hβm i
    have h2 := hle h1
    rw [Ideal.mem_comap, map_sub, map_one] at h2
    exact h2
  let ρ1 : Localization.Away L.denominator →+* O := IsLocalization.Away.lift L.denominator (hunit0 _ L.constantCoeff_denominator)
  have hρ1 : ∀ q, ρ1 (algebraMap _ _ q) = ρ0 q := fun q => IsLocalization.lift_eq _ _
  have hb1 : ∀ i, ρ1 (algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) _ (X i)) ∈ IsLocalRing.maximalIdeal O := by
    intro i
    rw [hρ1]
    simpa [ρ0] using hβm i
  have hev : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero L.denominator L.constantCoeff_denominator x = 1 → IsUnit (ρ1 x) := by
    intro x hx
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.isUnit_of_sub_one_mem
    have h5 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_sub_map_evalZero_mem_maximalIdeal L.denominator L.constantCoeff_denominator ρ1 hb1 x
    rw [hx, MvPolynomial.C_1, map_one, map_one] at h5
    exact h5
  have hJ : IsUnit (ρ1 Jd) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.isUnit_of_sub_one_mem
    have h5 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_mem_of_mem_variableIdeal L.denominator ρ1 _ hb1 hJd
    rw [map_sub, map_one] at h5
    exact h5
  have hF : IsUnit (ρ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.unitProduct L)) := by
    rw [show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.unitProduct L = ∏ k ∈ C.xs, L.units k from rfl, map_prod]
    exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
      (fun k hk => hev _ (L.units_spec k hk).2)
  let ρD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.LocalizedRing L Jd →+* O := IsLocalization.Away.lift (Jd * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.unitProduct L) (by rw [map_mul]; exact hJ.mul hF)
  have hρD : ∀ x, ρD (algebraMap _ _ x) = ρ1 x := fun x => IsLocalization.lift_eq _ _
  have hθk : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X k)) = Ideal.Quotient.mk _ (C.coord k) := fun k => rfl
  have hdiff : ∀ k, ρD (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.polynomialLift L Jd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X k))) - τb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X k))) ∈
      Ideal.span {c} := by
    intro k
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.polynomialLift, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP, eval₂_X, hρD, hθk, ← (L.coordinates_spec k).2]
    have e : τb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero L.denominator L.constantCoeff_denominator (L.coordinates k)) =
        ρ1 (algebraMap (MvPolynomial (Fin nB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p)) _ (MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.evalAtZero L.denominator L.constantCoeff_denominator (L.coordinates k)))) := by
      rw [hρ1]
      simp [ρ0]
    rw [e, ← map_sub]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.map_mem_of_mem_variableIdeal L.denominator ρ1 (Ideal.span {c}) (fun i => by rw [hρ1]; simpa [ρ0] using hβc i)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.sub_evalAtZero_mem _ _ _)
  letI alO : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) O := (ρD.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.polynomialLift L Jd)).toAlgebra
  letI alK : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C).toAlgebra
  haveI : Algebra.FormallyEtale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_formallyEtale C
  haveI : IsAdicComplete (Ideal.span {c}) O := Vp.complete c hc0 hc1
  have hcomm : ((Ideal.Quotient.mk (Ideal.span {c})).comp τb).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C) =
      (Ideal.Quotient.mk (Ideal.span {c})).comp (ρD.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.polynomialLift L Jd)) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.modP_ringHom_ext _ _ (fun k => ?_)
    simp only [RingHom.comp_apply]
    exact (Ideal.Quotient.eq.2 (by
      have h6 := hdiff k
      rw [← neg_mem_iff, neg_sub] at h6
      exact h6))
  let f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing S p →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n] O ⧸ Ideal.span {c} :=
    { toRingHom := (Ideal.Quotient.mk (Ideal.span {c})).comp τb
      commutes' := fun a => congrArg (fun φ => φ a) hcomm }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := Ideal.span {c}) f
  have hgθ : ∀ a, g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap (p := p) C a) = ρD (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.polynomialLift L Jd a) := fun a => g.commutes a
  have hgc : ∀ k, g k - τb k ∈ Ideal.span {c} := fun k => by
    have h7 := congrArg (fun φ => φ k) hg
    exact Ideal.Quotient.eq.1 h7
  have w : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.thetaHom (C := C) ≫ CommRingCat.ofHom g.toRingHom = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.polynomialLiftHom L Jd ≫ CommRingCat.ofHom ρD := by
    ext1
    ext a
    exact hgθ a
  let σ := (pushout.desc (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom ρD) w).hom
  have hσd : ∀ x, σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.rightInclusion L Jd x) = ρD x := fun x => by
    have h8 := congrArg (fun φ => φ.hom x) (pushout.inr_desc (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom ρD) w)
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.rightInclusion, σ] using h8
  have hσb : ∀ k, σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap L Jd k) = g k := fun k => by
    have h8 := congrArg (fun φ => φ.hom k) (pushout.inl_desc (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom ρD) w)
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap, σ] using h8
  have hσa : ∀ k, σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd k) = τb k := fun k => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap, RingHom.comp_apply, hσd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.baseMap, RingHom.comp_apply, RingHom.comp_apply, hρD, hρ1]
    simp [ρ0]
  refine ⟨σ, RingHom.ext hσa, fun i => ?_, fun k => ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.coordinate, hσd, hρD, hρ1]
    simp [ρ0]
  · rw [hσb, hσa]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hgc k)
    rw [← hy, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one y)) hc1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.PushoutPoints
