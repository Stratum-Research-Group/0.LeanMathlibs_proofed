import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.ChartTransport
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.untilt_norm_monomial (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {τ : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (e : Fin n → ℕ)
    (he : ∀ l, l ∉ C.xs → e l = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ l, C.coord l ^ e l)) = ∏ l, V.v (τ l) ^ e l := by
  rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_prod V hξ]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow V hξ]
  by_cases hl : l ∈ C.xs
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_coord_of_isLift V hj hξ hl]
  · rw [he l hl, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.untilt_norm_of_monomial_relation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : Fin n → O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))) (Del a b : S) (μ ν : Fin n → ℕ)
    (ha : IsUnit (j a)) (hb : IsUnit (j b))
    (hrel : j Del * j a - j (∏ l, C.coord l ^ μ l) * j b ∈ Ideal.span {j (C.equation p)})
    (hμ : ∀ l, l ∉ C.xs → μ l = 0) (hα : ∀ l, C.α l = 2 * μ l + ν l) (hν : ∀ l ∈ C.xs, 1 ≤ ν l) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j Del) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ μ l)) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ C.α l)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j (∏ l, C.coord l ^ μ l)) ^ 2 := by
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd
  constructor
  · have h1 := hN.2.2.2.2.2.2.1 _ _ hrel
    rw [hN.2.1, hN.2.1, hN.2.2.2.2.2.2.2.2.2.1 _ ha, hN.2.2.2.2.2.2.2.2.2.1 _ hb, mul_one, mul_one] at h1
    exact h1
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.untilt_norm_monomial V hj hd _ C.α_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.untilt_norm_monomial V hj hd _ hμ]
    have hsplit : ∏ l, V.v (τ l) ^ C.α l = (∏ l, V.v (τ l) ^ μ l) ^ 2 * ∏ l, V.v (τ l) ^ ν l := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => by rw [hα l, pow_add, ← pow_mul, mul_comm (μ l) 2]
    have hM0 : (∏ l, V.v (τ l) ^ μ l) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l _
      by_cases hl : l ∈ C.xs
      · exact pow_ne_zero _ (fun h0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.ne_zero_of_isLift_of_mem_logCoords V hj hl (V.eq_zero _ h0))
      · rw [hμ l hl, pow_zero]; exact one_ne_zero
    have hlt : V.v (∏ i, τ i ^ C.α i) < 1 := hj.2.2
    rw [map_prod] at hlt
    simp_rw [map_pow] at hlt
    obtain ⟨l, hl1⟩ : ∃ l, V.v (τ l) ^ C.α l < 1 := by
      by_contra hc
      push_neg at hc
      have : ∏ l, V.v (τ l) ^ C.α l = 1 :=
        Finset.prod_eq_one fun l _ => le_antisymm (pow_le_one₀ zero_le (V.le_one _)) (hc l)
      rw [this] at hlt; exact lt_irrefl _ hlt
    have hαl : C.α l ≠ 0 := by intro h0; rw [h0, pow_zero] at hl1; exact lt_irrefl _ hl1
    have hlx : l ∈ C.xs := by by_contra hc; exact hαl (C.α_zero l hc)
    have hvl : V.v (τ l) < 1 := by
      by_contra hc; push_neg at hc
      exact absurd hl1 (not_lt.2 (one_le_pow₀ hc))
    have hNlt : ∏ l, V.v (τ l) ^ ν l < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
      calc V.v (τ l) ^ ν l * ∏ x ∈ Finset.univ.erase l, V.v (τ x) ^ ν x ≤ V.v (τ l) ^ ν l * 1 :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_one' fun x _ => pow_le_one₀ zero_le (V.le_one _)) zero_le
        _ = V.v (τ l) ^ ν l := mul_one _
        _ ≤ V.v (τ l) := pow_le_of_le_one zero_le (V.le_one _) (by have := hν l hlx; omega)
        _ < 1 := hvl
    rw [hsplit]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 (pow_ne_zero 2 hM0)) hNlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.point_lift_comp (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S' S'' : Type u} [CommRing S'] [CommRing S''] (ι : S' →+* S'')
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (hxs : C''.xs = C'.xs) (hα : C''.α = C'.α)
    (ht : ∀ i, C''.coord i = ι (C'.coord i)) {j' : S'' →+* WittVector p O} {τ' : Fin n → O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C'' j' τ') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' (j'.comp ι) τ' := by
  obtain ⟨h1, h2, h3⟩ := hj
  refine ⟨fun i hi => ?_, by rw [← hα]; exact h2, by rw [← hα]; exact h3⟩
  obtain ⟨w, hw, he⟩ := h1 i (hxs ▸ hi)
  exact ⟨w, hw, by rw [RingHom.comp_apply, ← ht]; exact he⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.chart_nu_map {n : ℕ} {S' S'' : Type u} [CommRing S'] [CommRing S''] (ι : S' →+* S'')
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (hxs : C''.xs = C'.xs) (ht : ∀ i, C''.coord i = ι (C'.coord i)) (i : Fin n) :
    C''.logCoordOrOne i = ι (C'.logCoordOrOne i) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne; rw [hxs]; split_ifs
  · exact ht i
  · exact (map_one ι).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.chart_monomial_map {n : ℕ} {S' S'' : Type u} [CommRing S'] [CommRing S''] (ι : S' →+* S'')
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (ht : ∀ i, C''.coord i = ι (C'.coord i)) (e : Fin n → ℕ) :
    (∏ l, C''.coord l ^ e l) = ι (∏ l, C'.coord l ^ e l) := by
  rw [map_prod]; exact Finset.prod_congr rfl fun l _ => by rw [map_pow, ht]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.chart_equation_map {n : ℕ} {S' S'' : Type u} [CommRing S'] [CommRing S''] (ι : S' →+* S'')
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (hα : C''.α = C'.α) (ht : ∀ i, C''.coord i = ι (C'.coord i))
    (hg : C''.g = ι C'.g) : C''.equation p = ι (C'.equation p) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
  rw [map_sub, map_natCast, map_mul, hg, hα, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.chart_monomial_map ι C' C'' ht]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.jacobian_det_transport (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
    (ι : S' →+* S'') (C₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₀ C')
    (L'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₀ C'') (hxs : C''.xs = C'.xs) (hα : C''.α = C'.α) (ht : ∀ i, C''.coord i = ι (C'.coord i))
    (hΦ : L''.Φ = ι.comp L.Φ) (Del : S')
    (hJ : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C₀.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C₀.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C₀.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del) :
    ∀ (j' : S'' →+* WittVector p O) (τ' : Fin n → O) (J' : S'' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C'' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C'' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L''.Φ (C₀.coord i)) = algebraMap (WittVector p O) _ (j' (L''.Φ (C₀.coord i))) +
        algebraMap (WittVector p O) _ (j' (L''.Φ (C₀.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' (ι Del) := by
  intro j' τ' J' E hj hJJ hE0 hE
  refine hJ (j'.comp ι) τ' (J'.comp ι) E (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.point_lift_comp V ι C' C'' hxs hα ht hj) ⟨fun s => hJJ.1 (ι s), fun i => ?_⟩
    hE0 (fun i => ?_)
  · simp only [RingHom.comp_apply]; rw [← ht, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.chart_nu_map ι C' C'' hxs ht]; exact hJJ.2 i
  · have := hE i; simp only [hΦ, RingHom.comp_apply] at this; exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.kaehler_relation_transport {n : ℕ} {S' S'' : Type u} [CommRing S'] [CommRing S''] [Algebra S' S''] (x y : Fin n → S')
    (M : Matrix (Fin n) (Fin n) S')
    (h : ∀ i, KaehlerDifferential.D ℤ S' (x i) = ∑ k, M i k • KaehlerDifferential.D ℤ S' (y k)) (i : Fin n) :
    KaehlerDifferential.D ℤ S'' (algebraMap S' S'' (x i)) =
      ∑ k, (M.map (algebraMap S' S'')) i k • KaehlerDifferential.D ℤ S'' (algebraMap S' S'' (y k)) := by
  have := congrArg (KaehlerDifferential.map ℤ ℤ S' S'') (h i)
  rw [KaehlerDifferential.map_D, map_sum] at this
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, Matrix.map_apply, algebraMap_smul]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.ChartTransport
