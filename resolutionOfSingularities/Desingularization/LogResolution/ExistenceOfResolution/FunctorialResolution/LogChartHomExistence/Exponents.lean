import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.SaturatedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.Exponents
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.isUnit_away_of_dvd {R : Type u} [CommRing R] (h b : R) (hb : b ∣ h) :
    IsUnit (algebraMap R (Localization.Away h) b) := by
  obtain ⟨c, rfl⟩ := hb
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (b * c)) (b * c)
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_left this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_log_chart_hom_exponents {V : Scheme.{u}} (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    [IsDomain (χ'.S ⧸ Ideal.span {χ'.C.equation p})]
    (φ : (S ⧸ Ideal.span {C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (hspan : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, C.coord i ^ C.α i))} =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (∏ l, χ'.C.coord l ^ χ'.C.α l)})
    (q : Ideal (χ'.S ⧸ Ideal.span {χ'.C.equation p})) [q.IsPrime] :
    ∃ (h : χ'.S) (T u : Fin n → Localization.Away h) (a : Fin n → Fin χ'.n → ℕ),
      Ideal.Quotient.mk _ h ∉ q ∧ (∀ i, IsUnit (u i)) ∧
      (∀ i ∈ C.xs, T i = (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l ^ a i l) * u i) ∧
      (∀ i, Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).equation p}) (T i) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' (Localization.Away h) (φ (Ideal.Quotient.mk _ (C.coord i)))) ∧
      (∀ i l, a i l ≠ 0 → χ'.C.α l ≠ 0 ∧ Ideal.Quotient.mk _ (χ'.C.coord l) ∈ q) ∧ (∀ i ∉ C.xs, a i = 0) ∧
      (∀ l, Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∈ q → ∑ i ∈ C.xs, C.α i * a i l = χ'.C.α l) ∧
      (∀ l, Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∉ q →
        IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' (Localization.Away h)).coord l)) := by
  classical
  obtain ⟨a, s, t, hsupp, hs, ht, hst, hz, hexp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.exists_monomial_factorization p C χ'.C φ hspan q
  choose sl hsl using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {χ'.C.equation p}) (s i)
  choose tl htl using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {χ'.C.equation p}) (t i)
  set NV := Finset.univ.filter (fun l => Ideal.Quotient.mk (Ideal.span {χ'.C.equation p}) (χ'.C.coord l) ∉ q) with hNV
  set h : χ'.S := (∏ i, sl i * tl i) * ∏ l ∈ NV, χ'.C.coord l with hhdef
  have hhq : Ideal.Quotient.mk _ h ∉ q := by
    rw [hhdef, map_mul, map_prod, map_prod]
    intro hm
    rcases (Ideal.IsPrime.mem_or_mem ‹_› hm) with hm | hm
    · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_not_mem_of_prime _ _ (fun i _ => ?_) hm
      rw [map_mul, hsl, htl]
      exact fun h1 => (Ideal.IsPrime.mem_or_mem ‹_› h1).elim (hs i) (ht i)
    · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.prod_not_mem_of_prime _ _ (fun l hl => ?_) hm
      exact (Finset.mem_filter.1 hl).2
  have hdsl : ∀ i, sl i ∣ h := fun i => Dvd.dvd.mul_right
    ((Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem (fun i => sl i * tl i) (Finset.mem_univ i))) _
  have hdtl : ∀ i, tl i ∣ h := fun i => Dvd.dvd.mul_right
    ((Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem (fun i => sl i * tl i) (Finset.mem_univ i))) _
  set S1 := Localization.Away h
  have hsU : ∀ i, IsUnit (algebraMap χ'.S S1 (sl i)) := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.isUnit_away_of_dvd h _ (hdsl i)
  have htU : ∀ i, IsUnit (algebraMap χ'.S S1 (tl i)) := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.isUnit_away_of_dvd h _ (hdtl i)
  set u : Fin n → S1 := fun i => algebraMap χ'.S S1 (tl i) * ((hsU i).unit⁻¹ : S1ˣ) with hudef
  have huU : ∀ i, IsUnit (u i) := fun i => (htU i).mul (Units.isUnit _)
  have hsurj := fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S1).equation p})
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ' S1 (φ (Ideal.Quotient.mk _ (C.coord i))))
  set T : Fin n → S1 := fun i => if i ∈ C.xs then (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S1).coord l ^ a i l) * u i
    else Classical.choose (hsurj i) with hTdef
  refine ⟨h, T, u, a, hhq, huU, fun i hi => by simp only [hTdef, if_pos hi]; rfl, ?_, hsupp, hz, hexp, ?_⟩
  · intro i
    by_cases hi : i ∈ C.xs
    · simp only [hTdef, if_pos hi]
      have hσs : IsUnit (Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S1).equation p}) (algebraMap χ'.S S1 (sl i))) :=
        (hsU i).map _
      apply hσs.mul_left_cancel
      rw [← map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk, hsl, ← map_mul]
      have e1 : algebraMap χ'.S S1 (sl i) * ((∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ' S1).coord l ^ a i l) * u i) =
          algebraMap χ'.S S1 ((∏ l, χ'.C.coord l ^ a i l) * tl i) := by
        simp only [hudef, map_mul, map_prod, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_coord]
        have := (hsU i).mul_val_inv
        linear_combination (∏ l, (algebraMap χ'.S S1 (χ'.C.coord l)) ^ a i l) * algebraMap χ'.S S1 (tl i) * this
      rw [e1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk, hst i hi]
      congr 1
      rw [map_mul, map_prod, htl]
      simp only [map_pow]
      ring
    · simp only [hTdef, if_neg hi]
      exact Classical.choose_spec (hsurj i)
  · intro l hl
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_coord]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.isUnit_away_of_dvd h _ (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)) _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomExistence.Exponents
