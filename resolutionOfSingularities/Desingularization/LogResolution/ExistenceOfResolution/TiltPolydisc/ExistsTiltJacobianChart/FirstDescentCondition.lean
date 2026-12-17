import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.MonomialNorms
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.TiltChartEquation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.ChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.DescentDataAway
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.ChartDataAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.FirstDescentCondition
section
open NNReal Classical
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.firstDescentCondition_of_factor (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field kb] [Field Kb]
    [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (Rb : Subalgebra kb Kb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : Kb) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltChartPresentationAtBoundary D Tb Rb C' L Lb A' σ' z δ f₀) (Del : S')
    (M : Matrix (Fin D.n) (Fin D.n) S')
    (hJ : ∀ (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n D.S) (C₁' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₁ C₁'),
      (C₁ = D.C ∧ C₁' = C' ∧ HEq L₁ L) ∨ (C₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C ∧ C₁' = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C' ∧ HEq L₁ Lb) →
      ∀ (j' : S' →+* WittVector p O) (τ' : Fin D.n → O) (J' : S' →+* MvPowerSeries (Fin D.n) (WittVector p O))
        (E : Fin D.n → MvPowerSeries (Fin D.n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₁' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₁' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L₁.Φ (C₁.coord i)) = algebraMap (WittVector p O) _ (j' (L₁.Φ (C₁.coord i))) +
        algebraMap (WittVector p O) _ (j' (L₁.Φ (C₁.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del)
    (hM1 : ∀ i, KaehlerDifferential.D ℤ S' (L.Φ (D.C.coord i)) = ∑ k, M i k • KaehlerDifferential.D ℤ S' (C'.coord k))
    (hM2 : M.det * ∏ k, C'.logCoordOrOne k = Del * ∏ i, L.Φ (D.C.logCoordOrOne i))
    (μ : Fin D.n → ℕ) (h0 u0 : S') (hh0 : h0 ∉ z) (hu0 : u0 ∉ z)
    (hdp : Del * h0 - (∏ l, C'.coord l ^ μ l) * u0 ∈ Ideal.span {(p : S')}) (hμ0 : ∀ l, l ∉ C'.xs → μ l = 0)
    (h2 : ∀ l, 2 * μ l ≤ C'.α l) (h3 : ∀ l ∈ C'.xs, 2 * μ l + 1 ≤ C'.α l) :
    ∃ (S'' : Type u) (_ : CommRing S'') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'') (L'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'')
      (Lb'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'')) (A'' : Subalgebra kb Kb) (σ'' : S'' →+* A'')
      (z'' : Ideal S'') (δ'' : Fin D.n → ℕ) (f₀'' : Kb) (Del'' : S'') (μ'' : Fin D.n → ℕ),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltJacobianChart V D Tb Rb C'' L'' Lb'' A'' σ'' z'' δ'' f₀'' Del'' μ'' := by
  have hP' := hP
  obtain ⟨⟨-, -, -, -, -, -, -, -, hzP, -, -, htz, -⟩, hxα⟩ := hP'
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hdp
  set Y := ∏ l, C'.coord l ^ μ l with hY
  set X := ∏ l, C'.coord l ^ (C'.α l - μ l) with hX
  set br := u0 + X * C'.g * d with hbr
  have hxsplit : ∏ l, C'.coord l ^ C'.α l = Y * X := by
    rw [hY, hX, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by
      rw [← pow_add, Nat.add_sub_cancel' (le_trans (by omega) (h2 l))]
  have hrelFF : Del * h0 - Y * br = d * C'.equation p := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
    rw [hxsplit, hbr]
    linear_combination (-1 : S') * hd
  obtain ⟨l0, hl0⟩ : C'.xs.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h1 : ∏ l, C'.coord l ^ C'.α l = 1 :=
      Finset.prod_eq_one fun l _ => by rw [C'.α_zero l (by rw [hne]; exact Finset.notMem_empty l), pow_zero]
    exact hzP.ne_top ((Ideal.eq_top_iff_one z).2 (h1 ▸ hxα))
  have hXz : X ∈ z := by
    have hk : 1 ≤ C'.α l0 - μ l0 := by have := h3 l0 hl0; omega
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun l => C'.coord l ^ (C'.α l - μ l)) (Finset.mem_univ l0)
    rw [hX, hc]
    exact z.mul_mem_right _ (z.pow_mem_of_mem (htz l0 hl0) _ (by omega))
  have hbrz : br ∉ z := by
    intro h
    apply hu0
    have : u0 = br - X * C'.g * d := by rw [hbr]; ring
    rw [this]
    exact z.sub_mem h (z.mul_mem_right _ (z.mul_mem_right _ hXz))
  have hh : h0 * u0 * br ∉ z := by
    intro h
    rcases hzP.mem_or_mem h with h | h
    · rcases hzP.mem_or_mem h with h | h
      · exact hh0 h
      · exact hu0 h
    · exact hbrz h
  obtain ⟨S'', hR, hA, hloc, C'', L'', Lb'', A'', σ'', hxs, hα, ht, hg, hΦ, -, hP''⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartData_localizationAway (p := p) (Λ := Λ) (kb := kb) K Kb D Tb Rb S' C' L Lb A' σ' z δ f₀ hP (h0 * u0 * br) hh
  set φ : S' →+* S'' := algebraMap S' S'' with hφ
  have hrel : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.IsChartMap φ C' C'' := ⟨hxs, hα, ht, hg⟩
  have hz := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.algebraMap_mem_map_iff_of_away (S'' := S'') (h0 * u0 * br) z hh
  have hU : IsUnit (φ (h0 * u0 * br)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, map_mul] at hU
  have hbrU := isUnit_of_mul_isUnit_right hU
  have h0u0 := isUnit_of_mul_isUnit_left hU
  have h0U := isUnit_of_mul_isUnit_left h0u0
  have u0U := isUnit_of_mul_isUnit_right h0u0
  have hΦb : Lb''.Φ = φ.comp Lb.Φ := by rw [← hP''.1.1, hΦ, hP.1.1]
  have hY'' : ∏ l, C''.coord l ^ μ l = φ Y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.prod_pow_eq_map hrel μ
  have hmem : φ Del * φ h0 - (∏ l, C''.coord l ^ μ l) * φ br ∈ Ideal.span {C''.equation p} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.equation_eq_map hrel, hY'', ← map_mul, ← map_mul, ← map_sub, hrelFF, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hmemp : φ Del * φ h0 - (∏ l, C''.coord l ^ μ l) * φ u0 ∈ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'').equation p} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.span_equation_tiltChart, hY'', ← map_mul, ← map_mul, ← map_sub, ← hd, map_mul, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  set ν : Fin D.n → ℕ := fun l => C'.α l - 2 * μ l with hν
  have hαμ : ∀ l, C''.α l = 2 * μ l + ν l := fun l => by
    show C''.α l = 2 * μ l + (C'.α l - 2 * μ l); rw [hα]; have := h2 l; omega
  have hν1 : ∀ l ∈ C''.xs, 1 ≤ ν l := fun l hl => by
    rw [hxs] at hl; show 1 ≤ C'.α l - 2 * μ l; have := h3 l hl; omega
  have hμ0'' : ∀ l, l ∉ C''.xs → μ l = 0 := fun l hl => hμ0 l (by rw [← hxs]; exact hl)
  refine ⟨S'', hR, C'', L'', Lb'', A'', σ'', z.map φ, δ, f₀, φ Del, μ, hP'', ?_, ⟨M.map φ, fun i => ?_, ?_⟩,
    ⟨φ h0, φ br, fun h => hh0 ((hz h0).1 h), fun h => hbrz ((hz br).1 h), hmem⟩, hμ0'', ⟨ν, hαμ, hν1⟩, ?_⟩
  · intro C₁ C₁' L₁ hc j' τ' J' E hl hgg hE hEq
    rcases hc with ⟨rfl, rfl, hL⟩ | ⟨rfl, rfl, hL⟩
    · cases eq_of_heq hL
      refine hJ D.C C' L (Or.inl ⟨rfl, rfl, HEq.rfl⟩) (j'.comp φ) τ' (J'.comp φ) E (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPointLift_comp V hrel hl)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPowerSeriesExtension_comp hrel hgg) hE fun i => ?_
      have := hEq i
      rw [hΦ] at this
      exact this
    · cases eq_of_heq hL
      refine hJ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Lb (Or.inr ⟨rfl, rfl, HEq.rfl⟩) (j'.comp φ) τ' (J'.comp φ) E
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPointLift_comp V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isChartMap_tiltChart hrel) hl) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isPowerSeriesExtension_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isChartMap_tiltChart hrel) hgg) hE
        fun i => ?_
      have := hEq i
      rw [hΦb] at this
      exact this
  · rw [hΦ, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.kaehlerD_map_eq_sum φ _ _ M i (hM1 i)]
    simp only [ht]
  · rw [show (M.map φ).det = φ M.det from (RingHom.map_det φ M).symm, hΦ]
    simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.logFactor_eq_map hrel, ← map_prod, ← map_mul, hM2]
  · intro C₁' hc j' τ' hl hdist
    rcases hc with rfl | rfl
    · exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_eq_of_mul_sub_mem V C₁' j' (φ Del) (φ h0) (φ br) _ h0U hbrU hmem hdist,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_monomial_lt_sq V C₁' j' τ' hl hdist μ ν hαμ hν1 hμ0''⟩
    · exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_eq_of_mul_sub_mem V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'') j' (φ Del) (φ h0) (φ u0) _ h0U u0U hmemp hdist,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.untiltNorm_monomial_lt_sq V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'') j' τ' hl hdist μ ν hαμ hν1 hμ0''⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChart.FirstDescentCondition
