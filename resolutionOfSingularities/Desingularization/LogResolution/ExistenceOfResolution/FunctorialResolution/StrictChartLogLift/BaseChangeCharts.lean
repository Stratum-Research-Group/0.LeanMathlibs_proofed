import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.FormallyEtaleLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.Units
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.ExponentsOfMonomialDifference
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.BaseChangeCharts
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' : Type u) [CommRing S''] [Algebra χ.S S'']
  [Algebra.FormallyEtale χ.S S''] [Algebra.EssFiniteType χ.S S'']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart χ.n S'' where
  xs := χ.C.xs
  τ := (algebraMap χ.S S'').comp χ.C.τ
  etale := RingHom.FormallyEtale.comp χ.C.etale (RingHom.formallyEtale_algebraMap.2 inferInstance)
  eft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.essFiniteType_comp _ _ χ.C.eft (RingHom.essFiniteType_algebraMap.2 inferInstance)
  α := χ.C.α
  α_pos := χ.C.α_pos
  α_zero := χ.C.α_zero
  g := algebraMap χ.S S'' χ.C.g

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart_coordinate (i : Fin χ.n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ S'').coord i = algebraMap χ.S S'' (χ.C.coord i) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart_equation : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ S'').equation p = algebraMap χ.S S'' (χ.C.equation p) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart_coordinate, map_sub, map_mul, map_prod, map_pow, map_natCast]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.span_baseChangeChart_equation : Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ S'').equation p} = (Ideal.span {χ.C.equation p}).map (algebraMap χ.S S'') := by
  rw [Ideal.map_span, Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart_equation]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ S'').equation p}) :=
  Ideal.quotientMap _ (algebraMap χ.S S'') (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.span_baseChangeChart_equation]; exact Ideal.le_comap_map)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap_mk (x : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ S'' (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap χ.S S'' x) :=
  Ideal.quotientMap_mk

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.log_lift_of_monomial_presentation {V : Scheme.{u}} (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (φ : (S ⧸ Ideal.span {C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (q : Ideal (χ'.S ⧸ Ideal.span {χ'.C.equation p})) [q.IsPrime]
    (hq : Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ l, χ'.C.coord l ^ χ'.C.α l) ∈ q)
    (h : χ'.S) (T u : Fin n → Localization.Away h) (a : Fin n → Fin χ'.n → ℕ)
    (hhq : Ideal.Quotient.mk _ h ∉ q) (huU : ∀ i, IsUnit (u i))
    (hTx : ∀ i ∈ C.xs, T i = (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l ^ a i l) * u i)
    (hT : ∀ i, Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p}) (T i) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (φ (Ideal.Quotient.mk _ (C.coord i))))
    (hsupp : ∀ i l, a i l ≠ 0 → χ'.C.α l ≠ 0 ∧ Ideal.Quotient.mk _ (χ'.C.coord l) ∈ q)
    (hexp : ∀ l, Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∈ q →
      ∑ i ∈ C.xs, C.α i * a i l = χ'.C.α l)
    (hunit : ∀ l, Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∉ q →
        IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l)) :
    ∃ (S'' : Type u) (_ : CommRing S'') (_ : Algebra χ'.S S'') (_ : Algebra.FormallyEtale χ'.S S'')
      (_ : Algebra.EssFiniteType χ'.S S'')
      (q'' : Ideal (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' S'').equation p})) (_ : q''.IsPrime) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' S'')),
      q''.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'') = q ∧ IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S''))) ∧
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' S'').comp φ).comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ := by
  classical
  letI : Algebra (χ'.S ⧸ Ideal.span {χ'.C.equation p})
      (Localization.Away h ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p}) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p)).toAlgebra
  haveI hloc : IsLocalization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ' h)
      (Localization.Away h ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isLocalization_away_quotient χ' h
  have hdisj := (Ideal.disjoint_powers_iff_notMem_of_isPrime (I := q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ' h)).2 hhq
  haveI hq1 : (q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ' h)) _ q ‹_› hdisj
  have hq1c : (q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p))).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ' h)) _ ‹_› hdisj
  obtain ⟨l0, hl0q, hl0α⟩ : ∃ l, Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∈ q ∧ χ'.C.α l ≠ 0 := by
    rw [map_prod] at hq
    obtain ⟨l, -, hl⟩ := Ideal.IsPrime.prod_mem_iff.1 hq
    rw [map_pow] at hl
    refine ⟨l, Ideal.IsPrime.mem_of_pow_mem ‹_› _ hl, fun h0 => ?_⟩
    rw [h0, pow_zero] at hl
    exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 hl)
  have hmono := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.prod_pow_eq_monomial_mul_prod C.xs C.α C.α_zero a (fun l => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l)
    u T hTx
  have hψ : (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)).comp φ).comp (Ideal.Quotient.mk (Ideal.span {C.equation p}))) (C.equation p) = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  have hl : Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p})
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).τ (MvPolynomial.X l0)) ∈ q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p)) := by
    show Ideal.Quotient.mk _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l0) ∈ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_coord, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk]; exact Ideal.mem_map_of_mem _ hl0q
  have hβl0 : ∑ i ∈ C.xs, C.α i * a i l0 ≠ 0 := by rw [hexp l0 hl0q]; exact hl0α
  have hmon : (∏ i, T i ^ C.α i) ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).τ (MvPolynomial.X l0)} := by
    rw [hmono, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow (fun l => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l) _ l0 hβl0) _
  have hFF1 : ((p : ℕ) : Localization.Away h) - (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p ∈
      Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).τ (MvPolynomial.X l0)} := by
    have e : ((p : ℕ) : Localization.Away h) - (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p =
        (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).α i) *
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).g := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]; ring
    rw [e, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.dvd_prod_pow (fun l => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l) _ l0 hl0α) _
  obtain ⟨S2, _, τ2, j, Φ0, ρ2, hτ2e, hτ2f, hτ2X, -, hρk, hΦρ, hjρ, hΦt, hjFT, v, hv, hvq⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_lift_through_formally_etale.{u, 0} p (Fact.out : p.Prime).ne_zero C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).etale
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).eft (Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p}))
      Ideal.Quotient.mk_surjective ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p) Ideal.mk_ker
      (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h)).comp φ).comp (Ideal.Quotient.mk _)) hψ T (fun i => hT i)
      (q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p))) l0 hl hmon hFF1
  have hτ1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).τ = (algebraMap χ'.S (Localization.Away h)).comp χ'.C.τ := rfl
  have hjτ : j.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).τ = τ2 := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact congrArg (fun f : ℤ →+* S2 => f r)
        (RingHom.ext_int ((j.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).τ).comp MvPolynomial.C) (τ2.comp MvPolynomial.C))
    · intro l; exact (hτ2X l).symm
  let g : χ'.S →+* Localization.Away v := (algebraMap S2 (Localization.Away v)).comp (j.comp (algebraMap χ'.S (Localization.Away h)))
  letI alg'' : Algebra χ'.S (Localization.Away v) := g.toAlgebra
  have hgτ : g.comp χ'.C.τ = (algebraMap S2 (Localization.Away v)).comp τ2 := by
    rw [← hjτ, hτ1]; rfl
  have hFE : Algebra.FormallyEtale χ'.S (Localization.Away v) := by
    letI : Algebra (MvPolynomial (Fin χ'.n) ℤ) χ'.S := χ'.C.τ.toAlgebra
    letI : Algebra (MvPolynomial (Fin χ'.n) ℤ) (Localization.Away v) := (g.comp χ'.C.τ).toAlgebra
    haveI : IsScalarTower (MvPolynomial (Fin χ'.n) ℤ) χ'.S (Localization.Away v) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : Algebra.FormallyEtale (MvPolynomial (Fin χ'.n) ℤ) χ'.S := χ'.C.etale
    haveI : Algebra.FormallyEtale (MvPolynomial (Fin χ'.n) ℤ) (Localization.Away v) := by
      have : (g.comp χ'.C.τ).FormallyEtale := by rw [hgτ]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_localization_away τ2 hτ2e hτ2f v).1
      exact this
    exact Algebra.FormallyEtale.of_restrictScalars (R := MvPolynomial (Fin χ'.n) ℤ)
  have hEFT : Algebra.EssFiniteType χ'.S (Localization.Away v) := by
    letI : Algebra (MvPolynomial (Fin χ'.n) ℤ) χ'.S := χ'.C.τ.toAlgebra
    letI : Algebra (MvPolynomial (Fin χ'.n) ℤ) (Localization.Away v) := (g.comp χ'.C.τ).toAlgebra
    haveI : IsScalarTower (MvPolynomial (Fin χ'.n) ℤ) χ'.S (Localization.Away v) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : Algebra.EssFiniteType (MvPolynomial (Fin χ'.n) ℤ) (Localization.Away v) := by
      have : (g.comp χ'.C.τ).EssFiniteType := by rw [hgτ]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_localization_away τ2 hτ2e hτ2f v).2
      exact this
    exact Algebra.EssFiniteType.of_comp (MvPolynomial (Fin χ'.n) ℤ) χ'.S (Localization.Away v)
  have hvU : IsUnit (algebraMap S2 (Localization.Away v) v) := IsLocalization.Away.algebraMap_isUnit v
  have hFFS'' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' (Localization.Away v)).equation p =
      algebraMap S2 (Localization.Away v) (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart_equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining]; rfl
  let Wl : Fin χ'.n → Localization.Away h := fun l =>
    if hl : Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∈ q then 1
    else (((hunit l hl).unit⁻¹ : (Localization.Away h)ˣ) : Localization.Away h) ^ χ'.C.α l
  have hWU : ∀ l, IsUnit (Wl l) := by
    intro l
    by_cases hl : Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∈ q
    · simp only [Wl, dif_pos hl, isUnit_one]
    · simp only [Wl, dif_neg hl]; exact (Units.isUnit _).pow _
  have hβW : ∀ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l ^ (∑ i ∈ C.xs, C.α i * a i l) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l ^ χ'.C.α l * Wl l := by
    intro l
    by_cases hl : Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∈ q
    · simp only [Wl, dif_pos hl, mul_one, hexp l hl]
    · simp only [Wl, dif_neg hl]
      have h0 : ∑ i ∈ C.xs, C.α i * a i l = 0 := Finset.sum_eq_zero (fun i _ => by
        by_cases hil : a i l = 0
        · rw [hil, mul_zero]
        · exact absurd (hsupp i l hil).2 hl)
      rw [h0, pow_zero, ← mul_pow, (hunit l hl).mul_val_inv, one_pow]
  have hΦπ : Φ0 (∏ i, C.coord i ^ C.α i) = j (∏ i, T i ^ C.α i) := by
    simp only [map_prod, map_pow, hΦt]
  have e1 : ∏ i, T i ^ C.α i = (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l ^ χ'.C.α l) *
      ((∏ i ∈ C.xs, u i ^ C.α i) * ∏ l, Wl l) := by
    rw [hmono, Finset.prod_congr rfl (fun l _ => hβW l), Finset.prod_mul_distrib]; ring
  let Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' (Localization.Away v)) :=
    { Φ := (algebraMap S2 (Localization.Away v)).comp Φ0
      a := a
      a_zero := fun i l hl => by
        by_contra h0
        exact (hsupp i l h0).1 (χ'.C.α_zero l hl)
      u := fun i => algebraMap S2 (Localization.Away v) (j (u i))
      u_unit := fun i => ((huU i).map j).map _
      hx := fun i hi => by
        simp only [RingHom.comp_apply, hΦt, hTx i hi, map_mul, map_prod, map_pow]; rfl
      v := algebraMap S2 (Localization.Away v) v
      v_unit := hvU
      map_relation := by rw [RingHom.comp_apply, hv, map_mul, hFFS'']
      wπ := algebraMap S2 (Localization.Away v) (j ((∏ i ∈ C.xs, u i ^ C.α i) * ∏ l, Wl l))
      wπ_unit := ((IsUnit.mul (IsUnit.prod_iff.2 fun i _ => (huU i).pow _)
        (IsUnit.prod_iff.2 fun l _ => hWU l)).map j).map _
      hπ := by
        rw [RingHom.comp_apply, hΦπ, e1, map_mul, map_mul]
        congr 1
        simp only [map_prod, map_pow]; rfl }
  have hcle : Ideal.span {j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p)} ≤
      (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' (Localization.Away v)).equation p}).comap (algebraMap S2 (Localization.Away v)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← hFFS'']
    exact Ideal.subset_span rfl
  let cM : (S2 ⧸ Ideal.span {j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p)}) →+*
      (Localization.Away v ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' (Localization.Away v)).equation p}) :=
    Ideal.quotientMap _ (algebraMap S2 (Localization.Away v)) hcle
  have hK2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' (Localization.Away v) (p := p) =
      cM.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.quotientMapAlong ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p) j).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h))) := by
    apply Ideal.Quotient.ringHom_ext
    ext x
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk, cM, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.quotientMapAlong_mk, Ideal.quotientMap_mk]
    rfl
  have hK1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.quotientMapAlong_apply_of_quotient ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p) j ρ2 hρk hjρ
  have hcomm : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' (Localization.Away v)).comp φ).comp (Ideal.Quotient.mk _) =
      (Ideal.Quotient.mk _).comp Φ.Φ := by
    ext s
    rw [hK2]
    simp only [RingHom.comp_apply]
    have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (φ (Ideal.Quotient.mk _ s)) = ρ2 (Φ0 s) := (hΦρ s).symm
    rw [e2, hK1]
    rfl
  haveI hAway : @IsLocalization.Away _ _ (Ideal.Quotient.mk (Ideal.span {j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p)}) v)
      _ _ cM.toAlgebra :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isLocalization_away_quotient v (j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p)) (algebraMap S2 (Localization.Away v))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.isLocalization_away_localization v) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' (Localization.Away v)).equation p) hFFS'' cM (RingHom.ext fun _ => rfl)
  have hoc : IsOpenImmersion (Spec.map (CommRingCat.ofHom cM)) := by
    letI := cM.toAlgebra
    exact IsOpenImmersion.of_isLocalization (Ideal.Quotient.mk _ v)
  have hbij := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.quotientMapAlong_bijective ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p) j ρ2 hρk hjρ
  have hoι : IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.quotientMapAlong ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p) j))) := by
    haveI : IsIso (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.quotientMapAlong ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p) j)) :=
      inferInstanceAs (IsIso (RingEquiv.ofBijective _ hbij).toCommRingCatIso.hom)
    infer_instance
  have hoe : IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p)))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isOpenImmersion_localizationMap χ' h
  have hOI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeQuotientMap χ' (Localization.Away v) (p := p)))) := by
    rw [hK2, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp]
    infer_instance
  let ρb : (S2 ⧸ Ideal.span {j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p)}) →+*
      (Localization.Away h ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p}) :=
    Ideal.Quotient.lift _ ρ2 (fun a ha => by rw [← RingHom.mem_ker, hρk]; exact ha)
  have hρι : ∀ x, ρb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.quotientMapAlong ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p) j x) = x := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [ρb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.quotientMapAlong_mk, Ideal.Quotient.lift_mk, hjρ]
  haveI hq2 : ((q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p))).comap ρb).IsPrime := Ideal.comap_isPrime ρb _
  have hvq2 : Ideal.Quotient.mk _ v ∉ (q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p))).comap ρb := by
    intro hm
    rw [Ideal.mem_comap] at hm
    simp only [ρb, Ideal.Quotient.lift_mk] at hm
    exact hvq hm
  letI := cM.toAlgebra
  have hdisj2 := (Ideal.disjoint_powers_iff_notMem_of_isPrime
    (I := (q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p))).comap ρb) _).2 hvq2
  have hq'' := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _)
    (Localization.Away v ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' (Localization.Away v)).equation p}) _ hq2 hdisj2
  have hq''c := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers _)
    (Localization.Away v ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.baseChangeChart χ' (Localization.Away v)).equation p}) hq2 hdisj2
  refine ⟨Localization.Away v, inferInstance, alg'', hFE, hEFT, _, hq'', Φ, ?_, hOI, hcomm⟩
  rw [hK2, ← Ideal.comap_comap, ← Ideal.comap_comap]
  have e3 : Ideal.comap cM (Ideal.map (algebraMap _ _) ((q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p))).comap ρb)) =
      (q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p))).comap ρb := hq''c
  rw [e3]
  ext x
  simp only [Ideal.mem_comap, RingHom.comp_apply, hρι]
  show x ∈ Ideal.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p)) (q.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (p := p))) ↔ x ∈ q
  rw [hq1c]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartLogLift.BaseChangeCharts
