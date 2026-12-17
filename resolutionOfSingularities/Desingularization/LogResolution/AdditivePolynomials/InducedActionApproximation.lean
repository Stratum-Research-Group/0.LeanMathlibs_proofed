import Desingularization.LogResolution.AdditivePolynomials.FlowAffinoidCoefficients
universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  (Θ : Matrix (Fin U.M) (Fin U.M) U.O) (hΘint : ∀ a l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Θ a l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

include hT hΘint in
theorem exists_norm_sub_sum_lt_one_of_isInducedAction {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hiso : IsIsometryFixing (η.fieldRange : Set P) h)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)))
    (hΘ : ∀ a, H (U.jA (frameAffinoid U a)) = ∑ l, U.jO (Θ a l) * U.jA (frameAffinoid U l)) (N : ℕ) (y : U.AA)
    (hyd : ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0) (hy1 : ‖(y : P)‖ ≤ 1) :
    ∃ (s : Finset (Fin U.M →₀ ℕ)) (c : (Fin U.M →₀ ℕ) → U.O) (m : (Fin U.M →₀ ℕ) → U.AA),
      (∀ β, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧
        (∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ (m β)) = 0) ∧ ‖(m β : P)‖ ≤ 1) ∧
      ‖H (U.jA y) - ∑ β ∈ s, U.jO (c β) * U.jA (m β)‖ < 1 := by
  obtain ⟨G, hG, hQ⟩ := exists_integral_polynomial_norm_sub_lt_one U y hy1
  set Q := MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G with hQdef
  set F := transportedPolynomial U H hT Θ hΘint G hG with hF
  set q := p ^ N with hq
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos N
  let cf : (Fin U.M →₀ ℕ) → U.O := fun β => (F.coeff β : integralSubring U)
  let mb : (Fin U.M →₀ ℕ) → U.AA := fun β => truncatedTaylorProjection (flowAffinoid U B) B.b q (frameMonomial U β)
  refine ⟨F.support, cf, mb, fun β => ⟨(F.coeff β).2, fun n hn0 hn => coeff_flow_truncatedTaylorProjection_eq_zero U B N _ n hn0 hn,
    norm_truncatedTaylorProjection_le_one U B q _ (norm_frameMonomial_le_one U β)⟩, ?_⟩
  have hΦ := eval₂_transportedPolynomial_eq_rescale_map_flowAffinoid U B H hT Θ hΘint G hG hact hβ hΘ
  set Φ := MvPolynomial.eval₂ ((hasseTaylorSubringMap U B).comp (integralSubring U).subtype) (fun a => flowAffinoidMap U B (frameAffinoid U a)) F with hΦdef
  have hJ1 : Φ = ∑ β ∈ F.support, hasseTaylorSubringMap U B (cf β) * flowAffinoidMap U B (frameMonomial U β) :=
    eval₂_eq_sum_frameMonomial U (flowAffinoidMap U B) ((hasseTaylorSubringMap U B).comp (integralSubring U).subtype) F
  have hJ2 : ∑ β ∈ F.support, U.jO (cf β) * U.jA (frameMonomial U β) = H (U.jA Q) := by
    have e := eval₂_eq_sum_frameMonomial U U.jA (U.jO.comp (integralSubring U).subtype) F
    simp only [RingHom.comp_apply] at e
    rw [show (∑ β ∈ F.support, U.jO (cf β) * U.jA (frameMonomial U β)) =
      MvPolynomial.eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (frameAffinoid U a)) F from e.symm, eval₂_transportedPolynomial]
    change _ = ((H : U.OO →+* U.OO).comp U.jA) (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G)
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext z
      simp only [RingHom.comp_apply, ofBoundedSeries_transportedTaylor, ← ofAdjoinRange_subfieldToAffinoid, RingEquiv.coe_toRingHom]
    · funext a
      simp only [Function.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom, hΘ]
  have hχ : ‖U.jO (algebraMap P U.O (B.lam / h B.lam))‖ = 1 := by
    rw [norm_ofBoundedSeries, coe_algebraMap_boundedSeries, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, norm_div, hiso.1]
    exact div_self (norm_ne_zero_iff.2 B.lam_mem.2)
  have hY : ∀ n, 0 < n → n < q →
      ‖∑ β ∈ F.support, U.jO (cf β) * U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β)))‖ < 1 := by
    intro n hn0 hn
    have h1 : ‖PowerSeries.coeff n Φ -
        ∑ β ∈ F.support, U.jO (cf β) * U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β)))‖ < 1 := by
      rw [hJ1, map_sum, ← Finset.sum_sub_distrib]
      exact norm_sum_lt_one _ _ fun β _ =>
        norm_coeff_hasseTaylorSubringMap_mul_sub_lt_one U B (cf β) (F.coeff β).2 (frameMonomial U β) (norm_frameMonomial_le_one U β) n
    have h2 : ‖PowerSeries.coeff n Φ‖ < 1 := by
      rw [hΦ, PowerSeries.coeff_rescale, PowerSeries.coeff_map, RingHom.comp_apply]
      refine norm_mul_lt_one_of_le_of_lt ?_ ?_
      · exact (norm_pow_le' _ hn0).trans (by rw [hχ, one_pow])
      · rw [RingEquiv.coe_toRingHom, hact.1, norm_ofAdjoinRange, coe_coeff_flowAffinoid]
        have : PowerSeries.coeff n (B.ψ Q) = PowerSeries.coeff n (B.ψ (Q - y)) := by
          rw [map_sub, map_sub, hyd n hn0 hn, sub_zero]
        rw [this]
        refine lt_of_le_of_lt (B.mem _ n).2 ?_
        rw [show ((Q - y : U.AA) : P) = (Q : P) - y from rfl, norm_sub_rev]
        exact hQ
    have := norm_sub_lt_one h2 h1
    rwa [sub_sub_cancel] at this
  have hsplit : H (U.jA y) - ∑ β ∈ F.support, U.jO (cf β) * U.jA (mb β) =
      H (U.jA (y - Q)) + (H (U.jA Q) - ∑ β ∈ F.support, U.jO (cf β) * U.jA (frameMonomial U β)) -
      ∑ n ∈ Finset.Ico 1 q, U.jA ((-B.b) ^ n) *
        ∑ β ∈ F.support, U.jO (cf β) * U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β))) := by
    have e : ∀ β, U.jA (mb β) = U.jA (frameMonomial U β) +
        ∑ n ∈ Finset.Ico 1 q, U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β))) * U.jA ((-B.b) ^ n) := by
      intro β
      change U.jA (truncatedTaylorProjection (flowAffinoid U B) B.b q (frameMonomial U β)) = _
      have := sub_truncatedTaylorProjection U B q hq0 (frameMonomial U β)
      rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq] at this
      rw [← this, map_add, map_sum]
      simp only [map_mul]
    simp only [e, mul_add, Finset.sum_add_distrib, Finset.mul_sum, map_sub]
    rw [Finset.sum_comm (s := F.support)]
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hsplit, ← hJ2, sub_self, add_zero]
  refine norm_sub_lt_one ?_ (norm_sum_lt_one _ _ fun n hn => ?_)
  · rw [hact.1, norm_ofAdjoinRange]
    exact hQ
  · have hn' := Finset.mem_Ico.1 hn
    refine norm_mul_lt_one_of_le_of_lt ?_ (hY n (by omega) hn'.2)
    rw [norm_ofAdjoinRange, SubmonoidClass.coe_pow, norm_pow]
    have hb : ‖((-B.b : U.AA) : P)‖ ≤ 1 := by
      rw [show ((-B.b : U.AA) : P) = -(B.b : P) from rfl, norm_neg]
      exact B.b_le
    exact pow_le_one₀ (norm_nonneg _) hb

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
