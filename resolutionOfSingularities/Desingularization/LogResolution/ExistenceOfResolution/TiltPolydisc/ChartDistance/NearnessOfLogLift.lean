import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.NearnessOfLogLift
section
open NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isNear_and_chartDist_mul_le_of_logLift (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (Del : S')
    (hDel : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O)
      (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del)
    (hbir : ∀ s' : S', ∃ (u : S') (s s₁ : S) (N M : ℕ) (w : S'),
      u * w - L.Φ (∏ l, C.coord l ^ C.α l) ^ M ∈ Ideal.span {C'.equation p} ∧
      L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u - L.Φ s₁ ∈ Ideal.span {C'.equation p} ∧
      L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u * s' - L.Φ s ∈ Ideal.span {C'.equation p})
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (P₁ P₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin n → O) (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' P₁ τ₁)
    (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' P₂ τ₂)
    (hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (P₁.comp L.Φ) (P₂.comp L.Φ))
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (P₁.comp L.Φ) (P₂.comp L.Φ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (P₁ (C'.equation p)) (P₁ Del) ^ 2) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V P₁ P₂ ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' P₁ P₂ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (P₁ (C'.equation p)) (P₁ Del) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (P₁.comp L.Φ) (P₂.comp L.Φ) := by
  classical
  obtain ⟨τ, J, J', E, h, h', hτ, hJ, hJ', hE0, hEt, hEs, hh, hh', hsub, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_formalExpansionMaps_of_isLift V C C' L P₁ τ₁ h₁
  obtain ⟨τ₂', -, -, -, -, -, hτ₂, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_formalExpansionMaps_of_isLift V C C' L P₂ τ₂ h₂
  have hd₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (P₁ (C'.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' P₁ τ₁ h₁
  have hd₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (P₂ (C'.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' P₂ τ₂ h₂
  set ξ₂ := P₂ (C'.equation p) with hξ₂
  set m := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (P₁ (C'.equation p)) (P₁ Del) with hm
  have hm1 : m ≤ 1 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₁).2.2.2.2.2.1 _
  have hm21 : m ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hm1
  have hmpos : 0 < m := by
    by_contra h0
    have : m = 0 := le_antisymm (not_lt.1 h0) (by positivity)
    rw [this] at hd; simp at hd
  have hjac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = P₁ Del := hDel P₁ τ₁ J' E h₁ hJ' hE0 hEt
  have hcc : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = P₁ L.v * P₁ (C'.equation p) := by
    rw [← hh, hJ.1, RingHom.comp_apply, L.map_relation, map_mul]
  have hJm : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) = m := by
    rw [hcc, hjac, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_congr V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.span_singleton_isUnit_mul (L.v_unit.map P₁))]
  obtain ⟨ε, ψ, hψ, hspψ, hψc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V n S hAC C (P₁.comp L.Φ) (P₂.comp L.Φ) τ τ₂' J
    hτ hτ₂ hJ hsc (lt_of_lt_of_le hd hm21)
  have hΦFF : Ideal.span {(P₂.comp L.Φ) (C.equation p)} = Ideal.span {ξ₂} := by
    rw [RingHom.comp_apply, L.map_relation, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.span_singleton_isUnit_mul (L.v_unit.map P₂)]
  have hI : Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} = Ideal.span {ξ₂} := by
    rw [← hh, hspψ, hΦFF]
  have hψc' : ∀ s, (P₂.comp L.Φ) s - ψ (J s) ∈ Ideal.span {ξ₂} := fun s => hΦFF ▸ hψc s
  have hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (P₁.comp L.Φ) (P₂.comp L.Φ) := by
    obtain ⟨hl, hdv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S C (P₁.comp L.Φ) τ J ε ψ hτ hJ hψ
    rw [← hdv]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_congr V _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C _ τ hl) hspψ.symm (fun s => ?_)).symm
    have := hψc s
    rw [← hspψ] at this
    exact this
  have hrad2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) ^ 2 := by
    rw [hJm, hrad]; exact hd
  obtain ⟨ε', ψ', hψ', hrad', hsp', hE', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointTransport V n hAC _ _ h h' (J' L.v) E hτ.2.2 h₁.2.2
    hE0 hu hsub ε ψ hψ hrad2
  rw [hJm] at hrad'
  obtain ⟨hQ', hdQ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S' C' P₁ τ₁ J' ε' ψ' h₁ hJ' hψ'
  have hQFF : Ideal.span {ψ' (J' (C'.equation p))} = Ideal.span {ξ₂} := by rw [hh', hsp', hI]
  have hE'' : ∀ i, ψ' (E i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {ξ₂} :=
    fun i => hI ▸ hE' i
  have hrε : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < 1 := by rw [hrad]; exact lt_of_lt_of_le hd hm21
  have hrε' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' < 1 := by
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' * m < m * m := by
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' * m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε := hrad'
        _ < m ^ 2 := by rw [hrad]; exact hd
        _ = m * m := sq m
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_right h1 (by positivity)) hm1
  set Q' : S' →+* WittVector p O := ψ'.toRingHom.comp J' with hQdef
  have hQ'apply : ∀ s', Q' s' = ψ' (J' s') := fun _ => rfl
  have ht : ∀ i, (Q'.comp L.Φ) (C.coord i) - (P₂.comp L.Φ) (C.coord i) ∈ Ideal.span {ξ₂} := by
    intro i
    have e1 : (Q'.comp L.Φ) (C.coord i) = P₁ (L.Φ (C.coord i)) + P₁ (L.Φ (C.logCoordOrOne i)) * ψ' (E i) := by
      rw [RingHom.comp_apply, hQ'apply, hEt i, map_add, map_mul]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have e2 : ψ (J (C.coord i)) = P₁ (L.Φ (C.coord i)) + P₁ (L.Φ (C.logCoordOrOne i)) * WittVector.teichmuller p (ε i) := by
      rw [hJ.2 i, map_add, map_mul, hψ.2 i]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, RingHom.comp_apply]
    have h3 : (Q'.comp L.Φ) (C.coord i) - (P₂.comp L.Φ) (C.coord i) =
        P₁ (L.Φ (C.logCoordOrOne i)) * (ψ' (E i) - WittVector.teichmuller p (ε i)) -
          ((P₂.comp L.Φ) (C.coord i) - ψ (J (C.coord i))) := by
      rw [e1, e2]; ring
    rw [h3]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hE'' i)) (hψc' (C.coord i))
  have hs : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ₂ ((Q'.comp L.Φ) s - (P₂.comp L.Φ) s) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε) := by
    intro s
    have e : (Q'.comp L.Φ) s - (P₂.comp L.Φ) s =
        (ψ' (J' (L.Φ s)) - MvPowerSeries.constantCoeff (J' (L.Φ s))) -
        ((ψ (J s) - MvPowerSeries.constantCoeff (J s)) + ((P₂.comp L.Φ) s - ψ (J s))) := by
      rw [hJ'.1, hJ.1]; simp only [RingHom.comp_apply]; rw [hQ'apply]; ring
    rw [e]
    refine le_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_le V hd₂ _ _) (max_le_max (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_constantCoeff_le_ballRadius V hψ' hd₂ _) ?_)
    obtain ⟨-, -, hadd, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
    refine le_trans (hadd _ _) (max_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_constantCoeff_le_ballRadius V hψ hd₂ _) ?_)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_eq_zero_of_mem_span V hd₂ (hψc' s)]; positivity
  obtain ⟨c, hc⟩ := V.exists_val (max (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε)) (1/2)) (by positivity)
    (max_le (max_le hrε'.le hrε.le) (by norm_num))
  have hvc : V.v c < 1 := by rw [hc]; exact max_lt (max_lt hrε' hrε) (by norm_num)
  obtain ⟨-, -, -, hle, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
  have hag := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.sub_mem_span_distinguished_of_coord_sub_mem V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hd₂ C (Q'.comp L.Φ) (P₂.comp L.Φ) ht c hvc
    (fun s => (hle _ c).1 (by rw [hc]; exact le_trans (hs s) (le_max_left _ _)))
  have hQP : ∀ s', Q' s' - P₂ s' ∈ Ideal.span {ξ₂} := by
    intro s'
    obtain ⟨u, s, s₁, N, M, w, hw, hN1, hN2⟩ := hbir s'
    set X := L.Φ (∏ l, C.coord l ^ C.α l) with hX
    have hQF : Q' (C'.equation p) ∈ Ideal.span {ξ₂} := by
      rw [show Q' (C'.equation p) = ψ' (J' (C'.equation p)) from rfl, ← hQFF]
      exact Ideal.mem_span_singleton_self _
    have tQ : ∀ {x : S'}, x ∈ Ideal.span {C'.equation p} → Q' x ∈ Ideal.span {ξ₂} := fun hx =>
      (Ideal.span_singleton_le_iff_mem _).2 hQF (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.map_mem_span_singleton Q' hx)
    have tP : ∀ {x : S'}, x ∈ Ideal.span {C'.equation p} → P₂ x ∈ Ideal.span {ξ₂} := fun hx =>
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.map_mem_span_singleton P₂ hx
    have a1 := tQ hN1
    have a2 := tQ hN2
    have b1 := tP hN1
    have b2 := tP hN2
    have bw := tP hw
    have c1 := hag s
    have c2 := hag s₁
    simp only [map_sub, map_mul, map_pow, RingHom.comp_apply] at a1 a2 b1 b2 c1 c2 bw
    have hX0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ₂ (P₂ X) ≠ 0 := by
      obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
      rw [hX, L.hπ, map_mul, hmul, hunit _ (L.wπ_unit.map P₂), mul_one]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_ne_zero_of_isLift V h₂ hd₂
    have hu0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ₂ (P₂ u) ≠ 0 := by
      obtain ⟨-, hmul, -, -, -, -, hcongr, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
      have := hcongr _ _ bw
      rw [hmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow V hd₂] at this
      exact left_ne_zero_of_mul (this ▸ pow_ne_zero M hX0)
    have key : Ideal.Quotient.mk (Ideal.span {ξ₂}) ((P₂ X ^ N * P₂ u) * (Q' s' - P₂ s')) = 0 := by
      have a1' := Ideal.Quotient.eq.2 a1
      have a2' := Ideal.Quotient.eq.2 a2
      have b1' := Ideal.Quotient.eq.2 b1
      have b2' := Ideal.Quotient.eq.2 b2
      have c1' := Ideal.Quotient.eq.2 c1
      have c2' := Ideal.Quotient.eq.2 c2
      simp only [map_sub, map_mul, map_pow] at a1' a2' b1' b2' c1' c2' ⊢
      linear_combination (Ideal.Quotient.mk (Ideal.span {ξ₂}) (Q' s')) * b1' - b2' -
        (Ideal.Quotient.mk (Ideal.span {ξ₂}) (Q' s')) * c2' -
        (Ideal.Quotient.mk (Ideal.span {ξ₂}) (Q' s')) * a1' + a2' + c1'
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.mem_span_of_mul_mem_of_untiltNorm_ne_zero V hd₂ ?_ (Ideal.Quotient.eq_zero_iff_mem.1 key)
    obtain ⟨-, hmul, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
    rw [hmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow V hd₂]
    exact mul_ne_zero (pow_ne_zero N hX0) hu0
  have hdist : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' P₁ P₂ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' := by
    rw [← hdQ']
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_congr V _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' _ τ₁ hQ')
      (by rw [show Q' (C'.equation p) = ψ' (J' (C'.equation p)) from rfl, hQFF]) (fun s' => ?_)
    have := (Ideal.neg_mem_iff _).2 (hQP s')
    rw [neg_sub] at this
    rw [show Q' (C'.equation p) = ψ' (J' (C'.equation p)) from rfl, hQFF]
    exact this
  refine ⟨fun s' => ?_, ?_⟩
  · have e : P₂ s' - P₁ s' = -(Q' s' - P₂ s') + (ψ' (J' s') - MvPowerSeries.constantCoeff (J' s')) := by
      rw [hJ'.1, hQ'apply]; ring
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_constantCoeff_lt_one_of_untiltNorm_lt_one V hd₂
    rw [e]
    obtain ⟨-, -, hadd, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₂
    refine lt_of_le_of_lt (hadd _ _) (max_lt ?_ (lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_constantCoeff_le_ballRadius V hψ' hd₂ _) hrε'))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_eq_zero_of_mem_span V hd₂ ((Ideal.neg_mem_iff _).2 (hQP s'))]; exact zero_lt_one
  · rw [hdist, ← hrad]; exact hrad'

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.NearnessOfLogLift
