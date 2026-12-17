import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.ChartTransport
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartDataAway
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.LocalizationStep
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.jacobian_chart_localization_step (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (R : Subalgebra Λ K) {S' : Type u} [CommRing S']
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra Λ K)
    (σ' : S' →+* A') (z : Ideal S') (δ : Fin D.n → ℕ) (f₀ : K) (hpack : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentationAtBoundary D T R C' L Lb A' σ' z δ f₀)
    (Del : S') (M : Matrix (Fin D.n) (Fin D.n) S')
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
    (μ ν : Fin D.n → ℕ) (h₀ u₀ d : S') (hh₀ : h₀ ∉ z) (hu₀ : u₀ ∉ z)
    (hrel : Del * h₀ = (∏ l, C'.coord l ^ μ l) * u₀ + C'.equation p * d)
    (hμ : ∀ l, l ∉ C'.xs → μ l = 0) (hα : ∀ l, C'.α l = 2 * μ l + ν l) (hν : ∀ l ∈ C'.xs, 1 ≤ ν l) :
    ∃ (S'' : Type u) (_ : CommRing S'') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'') (L'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C'')
      (Lb'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'')) (A'' : Subalgebra Λ K) (σ'' : S'' →+* A'') (z'' : Ideal S'')
      (δ'' : Fin D.n → ℕ) (f₀'' : K) (Del'' : S'') (μ'' : Fin D.n → ℕ),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltJacobianChart V D T R C'' L'' Lb'' A'' σ'' z'' δ'' f₀'' Del'' μ'' := by
  classical
  have hz : z.IsPrime := hpack.1.2.2.2.2.2.2.2.2.1
  have htz : ∀ i ∈ C'.xs, C'.coord i ∈ z := hpack.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hxαz := hpack.2
  have hLL : L.Φ = Lb.Φ := hpack.1.1
  obtain ⟨l₀, hl₀⟩ : C'.xs.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0
    apply hz.ne_top; rw [Ideal.eq_top_iff_one]
    have : (∏ l, C'.coord l ^ C'.α l) = 1 :=
      Finset.prod_eq_one fun l _ => by rw [C'.α_zero l (by rw [h0]; exact Finset.notMem_empty l), pow_zero]
    rw [← this]; exact hxαz
  set β : Fin D.n → ℕ := fun l => C'.α l - μ l with hβ
  set br : S' := u₀ - (∏ l, C'.coord l ^ β l) * C'.g * d with hbr
  have hβz : (∏ l, C'.coord l ^ β l) ∈ z := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
    apply Ideal.mul_mem_right
    have h1 := hα l₀
    have h2 := hν l₀ hl₀
    have : 1 ≤ β l₀ := by simp only [hβ]; omega
    exact Ideal.pow_mem_of_mem _ (htz l₀ hl₀) _ (by omega)
  have hbrz : br ∉ z := by
    intro hb; apply hu₀
    have : u₀ = br + (∏ l, C'.coord l ^ β l) * C'.g * d := by rw [hbr]; ring
    rw [this]; exact z.add_mem hb (z.mul_mem_right _ (z.mul_mem_right _ hβz))
  have hmono : (∏ l, C'.coord l ^ μ l) * (∏ l, C'.coord l ^ β l) = ∏ l, C'.coord l ^ C'.α l := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => by
      rw [← pow_add]; congr 1; have := hα l; simp only [hβ]; omega
  have hrelp : Del * h₀ - (∏ l, C'.coord l ^ μ l) * br = (p : S') * d := by
    rw [hrel, hbr]; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation; linear_combination (C'.g * d) * hmono
  set h := h₀ * u₀ * br with hh
  have hhz : h ∉ z := by
    intro hm; rcases hz.mem_or_mem hm with hm | hm
    · rcases hz.mem_or_mem hm with hm | hm
      · exact hh₀ hm
      · exact hu₀ hm
    · exact hbrz hm
  obtain ⟨S'', _, _, hloc, C'', L'', Lb'', A'', σ'', hxs, hα'', ht, hg, hΦ, -, hpack''⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.logChartData_localizationAway (p := p) Λ kb K Kb D T R S' C' L Lb A' σ' z δ f₀ hpack h hhz
  set ι := algebraMap S' S'' with hι
  have hhu : IsUnit (ι h) := IsLocalization.Away.algebraMap_isUnit h
  rw [hh, map_mul, map_mul] at hhu
  have hh₀u : IsUnit (ι h₀) := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hhu)
  have hu₀u : IsUnit (ι u₀) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hhu)
  have hbru : IsUnit (ι br) := isUnit_of_mul_isUnit_right hhu
  have hz'' : (z.map ι).IsPrime := hpack''.1.2.2.2.2.2.2.2.2.1
  have hFF'' : C''.equation p = ι (C'.equation p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.chart_equation_map ι C' C'' hα'' ht hg
  have hS1 : ι Del * ι h₀ - (∏ l, C''.coord l ^ μ l) * ι u₀ = C''.equation p * ι d := by
    have := congrArg ι hrel
    simp only [map_mul, map_add] at this
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.chart_monomial_map ι C' C'' ht, hFF'']; linear_combination this
  have hS2 : ι Del * ι h₀ - (∏ l, C''.coord l ^ μ l) * ι br = (p : S'') * ι d := by
    have := congrArg ι hrelp
    simp only [map_mul, map_sub, map_natCast] at this
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.chart_monomial_map ι C' C'' ht]; linear_combination this
  refine ⟨S'', _, C'', L'', Lb'', A'', σ'', z.map ι, δ, f₀, ι Del, μ, hpack'', ?_, ?_, ?_, fun l hl => hμ l (hxs ▸ hl),
    ⟨ν, fun l => by rw [hα'']; exact hα l, fun l hl => hν l (hxs ▸ hl)⟩, ?_⟩
  · rintro C₁ C₁' L₁ (⟨h1, h2, hL⟩ | ⟨h1, h2, hL⟩)
    · subst C₁ C₁'
      have hL' := eq_of_heq hL
      subst L₁
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.jacobian_det_transport V ι D.C C' C'' L L'' hxs hα'' ht hΦ Del (hJ D.C C' L (Or.inl ⟨rfl, rfl, HEq.rfl⟩))
    · subst C₁ C₁'
      have hL' := eq_of_heq hL
      subst L₁
      have hΦb : Lb''.Φ = ι.comp Lb.Φ := by rw [← hpack''.1.1, hΦ, hLL]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.jacobian_det_transport V ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'') Lb Lb'' hxs hα'' ht hΦb Del
        (hJ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Lb (Or.inr ⟨rfl, rfl, HEq.rfl⟩))
  · refine ⟨M.map ι, fun i => ?_, ?_⟩
    · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.kaehler_relation_transport (S'' := S'') (fun i => L.Φ (D.C.coord i)) C'.coord M hM1 i
      rw [hΦ, RingHom.comp_apply]; simp only [ht]; exact this
    · have hν'' : ∀ k, C''.logCoordOrOne k = ι (C'.logCoordOrOne k) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.chart_nu_map ι C' C'' hxs ht
      have hdet : (M.map ι).det = ι M.det := (RingHom.map_det ι M).symm
      simp only [hν'', hΦ, RingHom.comp_apply]
      rw [hdet, ← map_prod, ← map_prod, ← map_mul, ← map_mul, hM2]
  · refine ⟨ι h₀, ι br, fun hm => hz''.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hh₀u),
      fun hm => hz''.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hbru), ?_⟩
    rw [hS2]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rintro C₁' (h1 | h1) j' τ' hj hd
    · subst C₁'
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.untilt_norm_of_monomial_relation V C'' j' τ' hj hd (ι Del) (ι h₀) (ι u₀) μ ν (hh₀u.map j') (hu₀u.map j') ?_
        (fun l hl => hμ l (hxs ▸ hl)) (fun l => by rw [hα'']; exact hα l) (fun l hl => hν l (hxs ▸ hl))
      rw [← map_mul j', ← map_mul j', ← map_sub j', hS1, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · subst C₁'
      have hFFt : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'').equation p = (p : S'') := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.equation_eq_of_cofactor_eq_zero (p := p) rfl
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.untilt_norm_of_monomial_relation V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'') j' τ' hj hd (ι Del) (ι h₀) (ι br) μ ν (hh₀u.map j') (hbru.map j') ?_
        (fun l hl => hμ l (hxs ▸ hl)) (fun l => by show C''.α l = _; rw [hα'']; exact hα l)
        (fun l hl => hν l (hxs ▸ hl))
      show j' (ι Del) * j' (ι h₀) - j' (∏ l, C''.coord l ^ μ l) * j' (ι br) ∈ Ideal.span {j' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'').equation p)}
      rw [hFFt, ← map_mul j', ← map_mul j', ← map_sub j', hS2, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.LocalizationStep
