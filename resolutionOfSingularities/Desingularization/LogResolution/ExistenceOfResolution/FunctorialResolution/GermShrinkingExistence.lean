import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.AwayLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.ChartEquations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.PrimesOfLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinkingExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.germ_shrink (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermShrinking.{u} p := by
  classical
  intro V s π ι B hCRS U z hzU hzZ χ L w hoi hw hrng hft hG
  obtain ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩ := hG
  haveI : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  haveI hSN : IsNoetherianRing χ.S := by
    obtain ⟨f, hf⟩ := hft
    letI := f.toAlgebra
    haveI : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) χ.S := hf
    exact Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) χ.S
  set P : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ w).asIdeal with hPdef
  set Q : Ideal χ.S := P.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) with hQdef
  have hA0 : ((Ideal.span {((p : ℕ) : χ.S)}).map (algebraMap χ.S (Localization.AtPrime Q))).IsPrime := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact (Ideal.Quotient.isDomain_iff_prime _).1 hG1
  obtain ⟨hA, hAQ, HA⟩ : ∃ h, h ∉ Q ∧ ∀ g : χ.S, h ∣ g → g ∉ Q → ∀ (R' : Type u) [CommRing R'] [Algebra χ.S R']
      [IsLocalization.Away g R'], ((Ideal.span {((p : ℕ) : χ.S)}).map (algebraMap χ.S R')).IsPrime :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isPrime_map_away_of_isPrime_atPrime Q _ hA0
  have hB0 : ((⊥ : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p})).map
      (algebraMap _ (Localization.AtPrime P))).IsPrime := by
    rw [Ideal.map_bot]; exact Ideal.isPrime_bot
  obtain ⟨hB, hBP, HB⟩ : ∃ h, h ∉ P ∧ ∀ g, h ∣ g → g ∉ P → ∀ (R' : Type u) [CommRing R']
      [Algebra (χ.S ⧸ Ideal.span {χ.C.equation p}) R'] [IsLocalization.Away g R'],
        ((⊥ : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p})).map (algebraMap _ R')).IsPrime :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isPrime_map_away_of_isPrime_atPrime P ⊥ hB0
  obtain ⟨hC, hCP, HC⟩ : ∃ h, h ∉ P ∧ ∀ {R' : Type u} [CommRing R'] (f : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* R'),
      IsUnit (f h) → (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap χ.c))).map f =
        (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (∏ i, χ.C.coord i ^ χ.C.α i)}).map f :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.map_eq_of_map_atPrime_eq P _ _ hG3
  have hfin : {n | (B n).Nonempty}.Finite := hCRS.2.2.2.2.2.2.2.1
  have hcl : ∀ n, IsClosed (B n) := hCRS.2.2.2.2.2.2.2.2.1
  have hD0 : ∀ n, ∃ h, h ∉ P ∧ ∀ u : χ.Domain, h ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ u).asIdeal →
      (χ.c.base u ∈ B n ↔ ∃ l ∈ L n, u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ l) :=
    fun n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.exists_basic_open_colors_eq χ w (B n) (hcl n) (L n) (hG4 n).2
  choose hD hDP HD using hD0
  have hE0 : ∀ l, ∃ h, h ∉ P ∧ (l ∈ χ.C.xs → ∀ g, h ∣ g → g ∉ P → ∀ (R' : Type u) [CommRing R']
      [Algebra (χ.S ⧸ Ideal.span {χ.C.equation p}) R'] [IsLocalization.Away g R'],
        Prime (algebraMap _ R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (χ.C.coord l)))) := by
    intro l
    by_cases hl : l ∈ χ.C.xs
    · obtain ⟨h, hP, H⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.prime_away_of_prime_atPrime P _ (hG5 l hl)
      exact ⟨h, hP, fun _ g hg gP R' _ _ _ => H g hg gP R'⟩
    · exact ⟨1, P.primeCompl.one_mem, fun h => absurd h hl⟩
  choose hE hEP HE using hE0
  set hbar := hB * hC * (∏ n ∈ hfin.toFinset, hD n) * ∏ l, hE l with hbar_def
  have hbarP : hbar ∉ P := by
    have : hbar ∈ P.primeCompl :=
      P.primeCompl.mul_mem (P.primeCompl.mul_mem (P.primeCompl.mul_mem hBP hCP)
        (P.primeCompl.prod_mem fun n _ => hDP n)) (P.primeCompl.prod_mem fun l _ => hEP l)
    exact this
  obtain ⟨h0, hh0⟩ := Ideal.Quotient.mk_surjective hbar
  have hmkA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ hA ∉ P := hAQ
  have hnotP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (hA * h0) ∉ P := by
    intro hm
    change Ideal.Quotient.mk _ (hA * h0) ∈ P at hm
    rw [map_mul, hh0] at hm
    rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
    · exact hmkA h
    · exact hbarP h
  have hdvd : ∀ x, x ∣ hbar → x ∣ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (hA * h0) := by
    intro x hx
    show x ∣ Ideal.Quotient.mk _ (hA * h0)
    rw [map_mul, hh0]
    exact Dvd.dvd.mul_left hx _
  have hdB : hB ∣ hbar := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right hB hC) _) _
  have hdC : hC ∣ hbar := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left hC hB) _) _
  have hdD : ∀ n, (B n).Nonempty → hD n ∣ hbar := fun n hn =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ ((Set.Finite.mem_toFinset hfin).2 hn)) _) _
  have hdE : ∀ l, hE l ∣ hbar := fun l => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) _
  refine ⟨hA * h0, hnotP, ?_⟩
  intro χ' hχ'
  obtain ⟨φ, φq, e, hloc, ht, hα, hxs, hg, hφq, hc, hoiq, hrgq, hπ, hzl, hft'⟩ := hχ'
  have hFF : χ'.C.equation p = φ (χ.C.equation p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.chartEquation_eq_map χ χ' φ e ht hα hg
  have hφqmk : ∀ x, φq (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (φ x) := fun x => RingHom.congr_fun hφq x
  letI alg1 : Algebra χ.S χ'.S := φ.toAlgebra
  haveI : IsLocalization.Away (hA * h0) χ'.S := hloc
  letI alg2 : Algebra (χ.S ⧸ Ideal.span {χ.C.equation p}) (χ'.S ⧸ Ideal.span {χ'.C.equation p}) := φq.toAlgebra
  haveI hloc2 : IsLocalization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (hA * h0)) (χ'.S ⧸ Ideal.span {χ'.C.equation p}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.isLocalization_away_quotient (hA * h0) (χ.C.equation p) φ hloc (χ'.C.equation p) hFF φq hφq
  have hunit : ∀ x, x ∣ hbar → IsUnit (φq x) := fun x hx =>
    isUnit_of_dvd_unit (map_dvd φq (hdvd x hx)) (IsLocalization.Away.algebraMap_isUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (hA * h0)))
  have hwr : w ∈ Set.range (Spec.map (CommRingCat.ofHom φq)).base := (hrgq w).1 hnotP
  have hrgc : Set.range χ'.c.base ⊆ Set.range χ.c.base := by
    rintro _ ⟨x, rfl⟩
    rw [hc]
    exact ⟨_, rfl⟩
  refine ⟨fun n => if (B n).Nonempty then (L n).map e.toEmbedding else ∅, ?_, ?_, ?_, ?_, ?_, hft' hft, ?_, ?_, ?_, ?_⟩
  · rw [hc]; haveI := hoiq; infer_instance
  · obtain ⟨w0, hw0⟩ := hwr
    refine ⟨w0, ?_⟩
    rw [hc]
    show χ.c.base ((Spec.map (CommRingCat.ofHom φq)).base w0) = z
    rw [hw0, hw]
  · exact hrgc.trans hrng
  · have H := HA (hA * h0) (dvd_mul_right _ _) hnotP χ'.S
    rw [Ideal.map_span, Set.image_singleton, map_natCast] at H
    exact (Ideal.Quotient.isDomain_iff_prime _).2 H
  · have H := HB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (hA * h0)) (hdvd _ hdB) hnotP (χ'.S ⧸ Ideal.span {χ'.C.equation p})
    rw [Ideal.map_bot] at H
    exact IsDomain.of_bot_isPrime _
  · rw [hπ π, HC φq (hunit hC hdC), Ideal.map_span, Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.monomial_eq_map_monomial χ χ' φ e ht hα]
    exact congrArg (fun x : χ'.S ⧸ Ideal.span {χ'.C.equation p} =>
      ((Ideal.span {x} : Ideal (χ'.S ⧸ Ideal.span {χ'.C.equation p})) : Set (χ'.S ⧸ Ideal.span {χ'.C.equation p}))) (hφqmk _)
  · intro n
    by_cases hn : (B n).Nonempty
    · simp only [if_pos hn]
      refine ⟨?_, ?_⟩
      · intro l' hl'
        rw [hxs]
        obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hl'
        exact Finset.mem_map_of_mem _ ((hG4 n).1 hl)
      · ext w'
        have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (hA * h0) ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ ((Spec.map (CommRingCat.ofHom φq)).base w')).asIdeal :=
          (hrgq _).2 ⟨w', rfl⟩
        have hDu : hD n ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartPoint χ ((Spec.map (CommRingCat.ofHom φq)).base w')).asIdeal :=
          fun hm => hu (Ideal.mem_of_dvd _ (hdvd _ (hdD n hn)) hm)
        have key := HD n _ hDu
        have hzl' : ∀ l, (Spec.map (CommRingCat.ofHom φq)).base w' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ l ↔ w' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ' (e l) := by
          intro l
          rw [← hzl l]; rfl
        simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, Finset.mem_map, Equiv.coe_toEmbedding]
        rw [hc]
        refine key.trans ?_
        constructor
        · rintro ⟨l, hl, hz⟩
          exact ⟨e l, ⟨l, hl, rfl⟩, (hzl' l).1 hz⟩
        · rintro ⟨_, ⟨l, hl, rfl⟩, hz⟩
          exact ⟨l, hl, (hzl' l).2 hz⟩
    · simp only [if_neg hn]
      rw [Set.not_nonempty_iff_eq_empty.1 hn]
      refine ⟨Finset.empty_subset _, ?_⟩
      simp
  · intro l' hl'
    rw [hxs] at hl'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hl'
    have H := HE l hl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (hA * h0)) (hdvd _ (hdE l)) hnotP (χ'.S ⧸ Ideal.span {χ'.C.equation p})
    show Prime (Ideal.Quotient.mk _ (χ'.C.coord (e l)))
    rw [ht, ← hφqmk]
    exact H
  · intro l' hl' m' hm' hne
    rw [hxs] at hl' hm'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hl'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
    have H := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinking.not_dvd_away_of_not_dvd_atPrime P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartQuotientMk χ (hA * h0)) hnotP (χ'.S ⧸ Ideal.span {χ'.C.equation p}) _ _
      (hG6 l hl m hm (fun h => hne (by rw [h])))
    show ¬ Ideal.Quotient.mk _ (χ'.C.coord (e l)) ∣ Ideal.Quotient.mk _ (χ'.C.coord (e m))
    rw [ht, ht, ← hφqmk, ← hφqmk]
    exact H

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinkingExistence
