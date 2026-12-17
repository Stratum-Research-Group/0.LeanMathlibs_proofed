import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.ChartTransport
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {S' S'' : Type u} [CommRing S'] [CommRing S''] (φ : S' →+* S'') {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.chart_nu_transport (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (hxs : C₂.xs = C₁.xs) (ht : ∀ i, C₂.coord i = φ (C₁.coord i)) (i : Fin n) :
    C₂.logCoordOrOne i = φ (C₁.logCoordOrOne i) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  rw [hxs]
  split_ifs
  · exact ht i
  · exact (map_one φ).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.chart_monomial_transport (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (ht : ∀ i, C₂.coord i = φ (C₁.coord i)) (d : Fin n → ℕ) :
    ∏ l, C₂.coord l ^ d l = φ (∏ l, C₁.coord l ^ d l) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun l _ => by rw [map_pow, ht]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.point_lift_transport (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (hxs : C₂.xs = C₁.xs) (hα : C₂.α = C₁.α)
    (ht : ∀ i, C₂.coord i = φ (C₁.coord i)) (j : S'' →+* WittVector p O) (τ : Fin n → O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₂ j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₁ (j.comp φ) τ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => ?_, by rw [← hα]; exact h2, by rw [← hα]; exact h3⟩
  obtain ⟨w, hw, hjw⟩ := h1 i (by rw [hxs]; exact hi)
  exact ⟨w, hw, by rw [RingHom.comp_apply, ← ht]; exact hjw⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.power_series_map_transport (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'') (hxs : C₂.xs = C₁.xs) (ht : ∀ i, C₂.coord i = φ (C₁.coord i))
    (j : S'' →+* WittVector p O) (J : S'' →+* MvPowerSeries (Fin n) (WittVector p O)) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₂ j J) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₁ (j.comp φ) (J.comp φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun s => h1 (φ s), fun i => ?_⟩
  simp only [RingHom.comp_apply]
  rw [← ht, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.chart_nu_transport φ C₁ C₂ hxs ht]
  exact h2 i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.not_mem_map_of_away {z : Ideal S'} (hz : z.IsPrime) [Algebra S' S''] (h : S') (hh : h ∉ z)
    [IsLocalization.Away h S''] (a : S') (ha : a ∉ z) : algebraMap S' S'' a ∉ z.map (algebraMap S' S'') := by
  have hdisj : Disjoint ((Submonoid.powers h : Submonoid S') : Set S') (z : Set S') := by
    refine Set.disjoint_left.mpr fun x hx hxz => ?_
    obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hx
    exact hh (hz.mem_of_pow_mem k hxz)
  have e := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) S'' hz hdisj
  intro hmem
  apply ha
  have : a ∈ Ideal.under S' (z.map (algebraMap S' S'')) := hmem
  rwa [e] at this

end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.untilt_jacobian_chart_localization (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (R : Subalgebra Λ K)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : K) (Del : S') (μ : Fin D.n → ℕ) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltJacobianChart V D T R C' L Lb A' σ' z δ f₀ Del μ)
    {S'' : Type u} [CommRing S''] [Algebra S' S'']
    (hloc : ∀ a, a ∉ z → algebraMap S' S'' a ∉ z.map (algebraMap S' S''))
    (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'') (L'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'') (Lb'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C''))
    (A'' : Subalgebra Λ K) (σ'' : S'' →+* A'')
    (hxs : C''.xs = C'.xs) (hα : C''.α = C'.α) (ht : ∀ i, C''.coord i = algebraMap S' S'' (C'.coord i))
    (hg : C''.g = algebraMap S' S'' C'.g) (hΦ : L''.Φ = (algebraMap S' S'').comp L.Φ)
    (hpk : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentationAtBoundary D T R C'' L'' Lb'' A'' σ'' (z.map (algebraMap S' S'')) δ f₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltJacobianChart V D T R C'' L'' Lb'' A'' σ'' (z.map (algebraMap S' S'')) δ f₀ (algebraMap S' S'' Del) μ := by
  obtain ⟨hpk0, hjac, ⟨M, hM1, hM2⟩, ⟨a, b, ha, hb, hab⟩, hμ, ⟨ν, hν1, hν2⟩, hnorm⟩ := h
  have hLb : Lb''.Φ = (algebraMap S' S'').comp Lb.Φ := by rw [← hpk.1.1, ← hpk0.1.1, hΦ]
  have hFF : C''.equation p = algebraMap S' S'' (C'.equation p) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
    rw [hα, hg, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.chart_monomial_transport (algebraMap S' S'') C' C'' ht C'.α, map_sub, map_mul, map_natCast]
  have hFFt : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'').equation p = algebraMap S' S'' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p) := by
    show (p : S'') - (∏ i, C''.coord i ^ C''.α i) * 0 = algebraMap S' S'' ((p : S') - (∏ i, C'.coord i ^ C'.α i) * 0)
    simp
  have key : ∀ (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S''), (C₁ = C' ∨ C₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') → C₂.xs = C₁.xs →
      C₂.α = C₁.α → (∀ i, C₂.coord i = algebraMap S' S'' (C₁.coord i)) → C₂.equation p = algebraMap S' S'' (C₁.equation p) →
      ∀ (j' : S'' →+* WittVector p O) (τ' : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₂ j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C₂.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₂.equation p)) (j' (algebraMap S' S'' Del)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₂.equation p)) (j' (∏ l, C₂.coord l ^ μ l)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₂.equation p)) (j' (∏ l, C₂.coord l ^ C₂.α l)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₂.equation p)) (j' (∏ l, C₂.coord l ^ μ l)) ^ 2 := by
    intro C₁ C₂ hC hxs' hα' ht' hFF' j' τ' hL hD
    have hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((j'.comp (algebraMap S' S'')) (C₁.equation p)) := by
      rw [RingHom.comp_apply, ← hFF']; exact hD
    obtain ⟨e1, e2⟩ := hnorm C₁ hC (j'.comp (algebraMap S' S'')) τ'
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.point_lift_transport (algebraMap S' S'') V C₁ C₂ hxs' hα' ht' j' τ' hL) hD'
    simp only [RingHom.comp_apply, ← hFF', ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.chart_monomial_transport (algebraMap S' S'') C₁ C₂ ht'] at e1 e2
    rw [hα']
    exact ⟨e1, e2⟩
  refine ⟨hpk, ?jac, ⟨(algebraMap S' S'').mapMatrix M, ?om1, ?om2⟩,
    ⟨algebraMap S' S'' a, algebraMap S' S'' b, hloc a ha, hloc b hb, ?cong⟩, by rwa [hxs],
    ⟨ν, by rwa [hα], by rwa [hxs]⟩, ?norm⟩
  case cong =>
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.chart_monomial_transport (algebraMap S' S'') C' C'' ht μ, ← map_mul, ← map_mul, ← map_sub]
    have := Ideal.mem_map_of_mem (algebraMap S' S'') hab
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at this
  case norm =>
    intro C₁' hc j' τ' hL hD
    rcases hc with rfl | rfl
    · exact key C' _ (Or.inl rfl) hxs hα ht hFF j' τ' hL hD
    · exact key (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'') (Or.inr rfl) hxs hα ht hFFt j' τ' hL hD
  case om1 =>
    intro i
    rw [hΦ, RingHom.comp_apply, ← KaehlerDifferential.map_D ℤ ℤ S' S'', hM1 i, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, RingHom.mapMatrix_apply, Matrix.map_apply, ht k,
      algebraMap_smul]
  case om2 =>
    have e1 : ∏ k, C''.logCoordOrOne k = algebraMap S' S'' (∏ k, C'.logCoordOrOne k) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun k _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.chart_nu_transport _ C' C'' hxs ht k
    rw [← RingHom.map_det, hΦ, e1, ← map_mul, hM2, map_mul, map_prod]
    rfl
  case jac =>
    intro C₁ C₁' L₁ hc j' τ' J' E hL hGG hE hJ
    rcases hc with ⟨rfl, rfl, hL₁⟩ | ⟨rfl, rfl, hL₁⟩
    · obtain rfl := eq_of_heq hL₁
      exact hjac D.C C' L (Or.inl ⟨rfl, rfl, HEq.rfl⟩) (j'.comp (algebraMap S' S'')) τ'
        (J'.comp (algebraMap S' S'')) E (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.point_lift_transport _ V C' _ hxs hα ht j' τ' hL) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.power_series_map_transport _ C' _ hxs ht j' J' hGG) hE
        (fun i => by have := hJ i; rw [hΦ] at this; exact this)
    · obtain rfl := eq_of_heq hL₁
      exact hjac (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Lb (Or.inr ⟨rfl, rfl, HEq.rfl⟩) (j'.comp (algebraMap S' S'')) τ'
        (J'.comp (algebraMap S' S'')) E (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.point_lift_transport _ V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'') hxs hα ht j' τ' hL)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.power_series_map_transport _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'') hxs ht j' J' hGG) hE
        (fun i => by have := hJ i; rw [hLb] at this; exact this)

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.ChartTransport
