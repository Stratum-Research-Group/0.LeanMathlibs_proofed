import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.SchwarzLemma
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.CartierNormConstancy
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.powerSeriesExtension_monomial_eq_teichmuller_mul_unit (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j : S →+* WittVector p O} {τ : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)} (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) :
    ∃ u : MvPowerSeries (Fin n) (WittVector p O), IsUnit u ∧
      J (∏ i, C.coord i ^ C.α i) =
        algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ i, τ i ^ C.α i)) * u := by
  have hfac : ∀ i, ∃ u : MvPowerSeries (Fin n) (WittVector p O), IsUnit u ∧
      J (C.coord i ^ C.α i) =
        algebraMap (WittVector p O) _ (WittVector.teichmuller p (τ i ^ C.α i)) * u := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hj.1 i hi
      refine ⟨(algebraMap (WittVector p O) _ w * (1 + MvPowerSeries.X i)) ^ C.α i, ?_, ?_⟩
      · refine IsUnit.pow _ ((hw.map _).mul ?_)
        exact MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
      · have hν : C.logCoordOrOne i = C.coord i := if_pos hi
        rw [map_pow, hJ.2 i, hν, he, map_pow, map_pow, ← mul_pow]
        congr 1
        simp only [map_mul]
        ring
    · refine ⟨1, isUnit_one, ?_⟩
      rw [C.α_zero i hi, pow_zero, pow_zero, map_one, map_one, map_one, mul_one]
  choose u hu hJu using hfac
  refine ⟨∏ i, u i, ?_, ?_⟩
  · have : (∏ i, u i) = ((∏ i, (hu i).unit : (MvPowerSeries (Fin n) (WittVector p O))ˣ) :
        MvPowerSeries (Fin n) (WittVector p O)) := by
      simp [Units.coe_prod]
    rw [this]; exact Units.isUnit _
  · rw [map_prod, Finset.prod_congr rfl (fun i _ => hJu i), Finset.prod_mul_distrib, map_prod,
      map_prod]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_generator_eq (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j j' : S →+* WittVector p O} {τ τ' : Fin n → O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ') (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1)
    (g c h b : S) (m N : ℕ) (hcu : IsUnit (j c))
    (hrel : c ^ m * (∏ i, C.coord i ^ C.α i) ^ N - g * h = C.equation p * b) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j g) := by
  obtain ⟨⟨J, hJ⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n S C j
  obtain ⟨h0, hΦ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries V n S C j τ J hj hJ
  obtain ⟨ε, ψ, hε, hspan, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V n S hAC C j j' τ τ' J hj hj' hJ hc hd
  obtain ⟨u, hu, hJm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.powerSeriesExtension_monomial_eq_teichmuller_mul_unit V C hj hJ
  have hπ₀ : V.v (∏ i, τ i ^ C.α i) < 1 := hj.2.2
  have hc₀ : (∏ i, τ i ^ C.α i) ^ N ≠ 0 := by
    intro h0'
    have hv : V.v ((∏ i, τ i ^ C.α i) ^ N) = 0 := by rw [h0', map_zero]
    rw [map_pow] at hv
    exact hj.2.1 (V.eq_zero _ (pow_eq_zero_iff'.mp hv).1)
  have hJc : IsUnit (J c) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hJ.1 c]; exact hcu)
  have hrelJ := congrArg J hrel
  rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, hJm, hΦ] at hrelJ
  have hmem : J g * J h - algebraMap (WittVector p O) _
      (WittVector.teichmuller p ((∏ i, τ i ^ C.α i) ^ N)) * (J c ^ m * u ^ N) ∈
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h0} := by
    have e : J g * J h - algebraMap (WittVector p O) _
        (WittVector.teichmuller p ((∏ i, τ i ^ C.α i) ^ N)) * (J c ^ m * u ^ N) =
        -(_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h0 * J b) := by
      rw [← hrelJ, map_pow, map_pow]; ring
    rw [e]; exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have key := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst V n (∏ i, τ i ^ C.α i) ((∏ i, τ i ^ C.α i) ^ N) h0 (J g) (J h)
    (J c ^ m * u ^ N) hπ₀ hc₀ ((hJc.pow m).mul (hu.pow N)) hmem ε ψ hε).1
  rw [← hΦ, hJ.1, hJ.1] at key
  rw [← key, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq V hspan]
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C j' τ' hj'
  exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd').2.2.2.2.2.2.1 (ψ (J g)) (j' g) (by
    have := (Ideal.neg_mem_iff _).2 (hcong g); simpa using this)).symm

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.valuation_eq_one_of_isUnit (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {a : O} (ha : IsUnit a) : Vp.v a = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : Vp.v a * Vp.v b = 1 := by rw [← map_mul, hb, map_one]
  have ha1 := Vp.le_one a
  have hb1 := Vp.le_one b
  by_contra hne
  have hlt : Vp.v a < 1 := lt_of_le_of_ne ha1 hne
  have : Vp.v a * Vp.v b < 1 := lt_of_le_of_lt (mul_le_of_le_one_right bot_le hb1) hlt
  exact absurd h1 (ne_of_lt this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.isUnit_of_hasSameCenter (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S]
    {j j' : S →+* WittVector p O}
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j') {c : S} (hu : IsUnit (j c)) : IsUnit (j' c) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.isUnit_iff_isUnit_coeff_zero] at hu ⊢
  have h1 : Vp.v ((j c).coeff 0) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.valuation_eq_one_of_isUnit Vp hu
  have h2 : Vp.v ((j' c).coeff 0 - (j c).coeff 0) < 1 := by
    have := hc c
    rwa [map_sub] at this
  have h3 : Vp.v ((j' c).coeff 0) = 1 := by
    have e : (j' c).coeff 0 = (j c).coeff 0 + ((j' c).coeff 0 - (j c).coeff 0) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h2), h1]
  obtain ⟨d, hd⟩ := Vp.dvd_of_le 1 ((j' c).coeff 0) (by rw [h3, map_one])
  exact ⟨⟨_, d, hd.symm, by rw [mul_comm]; exact hd.symm⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_eq_untiltNorm_generator (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (I : V.IdealSheafData) (g : χ.S)
    (hg : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c))
    (hdiv : ∀ x : χ.S, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) →
      ∃ c a b : χ.S, IsUnit (j c) ∧ c * x - g * a = χ.C.equation p * b) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j I = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j g) : ℝ) := by
  refine le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le Vp χ j I hg fun x hx => ?_)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j I hg)
  obtain ⟨c, a, b, hcu, hab⟩ := hdiv x hx
  have hD := hj.2
  obtain ⟨-, hmul, -, -, -, -, hcong, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (χ.C.equation p)) hD
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (c * x)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (g * a)) :=
    hcong _ _ (by
      rw [← map_sub, hab, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  rw [map_mul, map_mul, hmul, hmul, hunit _ hcu, one_mul] at e1
  rw [e1]
  have ha := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp (j (χ.C.equation p)) (j a)
  exact_mod_cast mul_le_of_le_one_right bot_le ha

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.cartier_norm_constant_of_local_generator (p : ℕ) [Fact p.Prime] (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.HasLocalGeneratorOnStrictCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.CartierNormConstantOnBalls.{u} p := by
  intro s X J hJ hsupp O _ _ _ Vp hAC hF χ L γ hχ j j' hj hj' hc hd
  obtain ⟨g, hg, hdiv, N, c, h, b, hcu, hrel⟩ := hL s X J hJ hsupp O Vp hAC hF χ L γ hχ j hj
  have hdiv' : ∀ x : χ.S, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c) →
      ∃ c a b : χ.S, IsUnit (j' c) ∧ c * x - g * a = χ.C.equation p * b := fun x hx => by
    obtain ⟨c, a, b, hu, e⟩ := hdiv x hx
    exact ⟨c, a, b, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.isUnit_of_hasSameCenter Vp hc hu, e⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_eq_untiltNorm_generator Vp χ j' hj' J g hg hdiv', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltIdealNorm_eq_untiltNorm_generator Vp χ j hj J g hg hdiv]
  obtain ⟨⟨τ, hLj⟩, -⟩ := hj
  obtain ⟨⟨τ', hLj'⟩, -⟩ := hj'
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1 := by exact_mod_cast hd
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_generator_eq Vp hAC χ.C hLj hLj' hc hd1 g c h b 1 N hcu (by rw [pow_one]; exact hrel)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.CartierNormConstancy
