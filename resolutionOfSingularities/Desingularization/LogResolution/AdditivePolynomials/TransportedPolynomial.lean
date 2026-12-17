import Desingularization.LogResolution.AdditivePolynomials.FrameBasis
universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  (Θ : Matrix (Fin U.M) (Fin U.M) U.O) (hΘint : ∀ a l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Θ a l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  (G : MvPolynomial (Fin U.M) U.K') (hG : ∀ α, ‖((G.coeff α : U.K') : P)‖ ≤ 1)

noncomputable def transportedPolynomial : MvPolynomial (Fin U.M) (integralSubring U) :=
  ∑ α ∈ G.support, MvPolynomial.C (⟨transportedTaylor U H hT (G.coeff α),
    hasIntegralCoeffs_of_supNorm_le_one U (by rw [supNorm_transportedTaylor]; exact hG α)⟩ : integralSubring U) *
    α.prod (fun a e => (∑ l, MvPolynomial.C (⟨Θ a l, hΘint a l⟩ : integralSubring U) * MvPolynomial.X l) ^ e)

lemma eval₂_transportedPolynomial {S : Type*} [CommRing S] (φ : U.O →+* S) (v : Fin U.M → S) :
    MvPolynomial.eval₂ (φ.comp (integralSubring U).subtype) v (transportedPolynomial U H hT Θ hΘint G hG) =
      MvPolynomial.eval₂ (φ.comp (transportedTaylor U H hT)) (fun a => ∑ l, φ (Θ a l) * v l) G := by
  conv_rhs => rw [MvPolynomial.as_sum G]
  simp only [transportedPolynomial, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, Finsupp.prod, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, RingHom.comp_apply, Subring.coe_subtype]

noncomputable def hasseTaylorSubringMap : U.O →+* PowerSeries U.OO := (PowerSeries.map U.jO).comp (hasseTaylorSubring U B)

noncomputable def flowAffinoidMap : U.AA →+* PowerSeries U.OO := (PowerSeries.map U.jA).comp (flowAffinoid U B)

lemma flowAffinoidMap_subfieldToAffinoid (z : U.K') : flowAffinoidMap U B (subfieldToAffinoid U z) = hasseTaylorSubringMap U B (U.taylor z) := by
  have hpt := RingHom.congr_fun (hasseTaylorSubring_comp_taylor U B) z
  simp only [RingHom.comp_apply] at hpt
  ext n
  simp only [flowAffinoidMap, hasseTaylorSubringMap, RingHom.comp_apply, PowerSeries.coeff_map, flowAffinoid_subfieldToAffinoid, hpt, ofAdjoinRange_subfieldToAffinoid]

lemma flowAffinoid_basisElement (m : Fin U.M) : flowAffinoid U B (basisElement U m) = PowerSeries.C (basisElement U m) := by
  apply eq_of_map_eq_of_injective U.AA.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowAffinoid, PowerSeries.map_C, basisElement, B.flow_embedding]; rfl

lemma flowAffinoidMap_basisElement (m : Fin U.M) : flowAffinoidMap U B (basisElement U m) = PowerSeries.C (U.jA (basisElement U m)) := by
  rw [flowAffinoidMap, RingHom.comp_apply, flowAffinoid_basisElement, PowerSeries.map_C]

theorem eval₂_transportedPolynomial_eq_rescale_map_flowAffinoid {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)))
    (hΘ : ∀ a, H (U.jA (frameAffinoid U a)) = ∑ l, U.jO (Θ a l) * U.jA (frameAffinoid U l)) :
    MvPolynomial.eval₂ ((hasseTaylorSubringMap U B).comp (integralSubring U).subtype) (fun a => flowAffinoidMap U B (frameAffinoid U a))
        (transportedPolynomial U H hT Θ hΘint G hG) =
      PowerSeries.rescale (U.jO (algebraMap P U.O (B.lam / h B.lam)))
        (PowerSeries.map ((H : U.OO →+* U.OO).comp U.jA)
          (flowAffinoid U B (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G))) := by
  set χO := U.jO (algebraMap P U.O (B.lam / h B.lam))
  set Rc : U.AA →+* PowerSeries U.OO := (PowerSeries.rescale χO).comp
    ((PowerSeries.map ((H : U.OO →+* U.OO).comp U.jA)).comp (flowAffinoid U B)) with hRc
  have hfix : ∀ m, H (U.jA (basisElement U m)) = U.jA (basisElement U m) := fun m => hact.2.1 (U.h m)
  have hpT := fun z => RingHom.congr_fun (hasseTaylorSubring_comp_transportedTaylor U B H hT hact hβ) z
  simp only [RingHom.comp_apply] at hpT
  have hf : (hasseTaylorSubringMap U B).comp (transportedTaylor U H hT) = Rc.comp (subfieldToAffinoid U) := by
    ext z n
    simp only [Rc, hasseTaylorSubringMap, RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_rescale, hpT,
      flowAffinoid_subfieldToAffinoid, map_mul, map_pow, ofAdjoinRange_subfieldToAffinoid, RingEquiv.coe_toRingHom, χO, ofBoundedSeries_transportedTaylor]
  have hRe : ∀ m, Rc (basisElement U m) = PowerSeries.C (U.jA (basisElement U m)) := by
    intro m
    simp only [Rc, RingHom.comp_apply, flowAffinoid_basisElement, PowerSeries.map_C, RingEquiv.coe_toRingHom, hfix,
      rescale_C_eq]
  have hv : ∀ a, ∑ l, hasseTaylorSubringMap U B (Θ a l) * flowAffinoidMap U B (frameAffinoid U l) = Rc (frameAffinoid U a) := by
    intro a
    have e1 : Rc (frameAffinoid U a) = ∑ m, hasseTaylorSubringMap U B (transportedTaylor U H hT (frameMatrix U a m)) * PowerSeries.C (U.jA (basisElement U m)) := by
      rw [frameAffinoid_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, hRe, ← RingHom.comp_apply Rc (subfieldToAffinoid U), ← hf, RingHom.comp_apply]
    rw [e1]
    simp only [frameAffinoid_eq_sum U, map_sum, map_mul, flowAffinoidMap_subfieldToAffinoid, flowAffinoidMap_basisElement, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sum_mul_taylor_frameMatrix_eq_transportedTaylor U H hT hact Θ hΘ a m, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; ring
  rw [eval₂_transportedPolynomial]
  change _ = Rc (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G)
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  congr 1
  funext a
  exact hv a

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
