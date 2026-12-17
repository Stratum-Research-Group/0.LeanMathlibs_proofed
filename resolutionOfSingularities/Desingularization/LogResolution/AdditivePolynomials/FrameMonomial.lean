import Desingularization.LogResolution.AdditivePolynomials.TransportedPolynomial
universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U)

noncomputable def frameMonomial (β : Fin U.M →₀ ℕ) : U.AA := β.prod fun a e => frameAffinoid U a ^ e

lemma norm_frameMonomial_le_one (β : Fin U.M →₀ ℕ) : ‖((frameMonomial U β : U.AA) : P)‖ ≤ 1 := by
  have h : ((frameMonomial U β : U.AA) : P) = β.prod fun a e => U.x a ^ e := by
    simp [frameMonomial, Finsupp.prod, frameAffinoid]
  rw [h]
  exact norm_finsuppProd_pow_le_one _ (fun a => (U.aff.1 a).2) _

lemma eval₂_eq_sum_frameMonomial {S : Type*} [CommRing S] (φ : U.AA →+* S) (g : integralSubring U →+* S)
    (F : MvPolynomial (Fin U.M) (integralSubring U)) :
    MvPolynomial.eval₂ g (fun a => φ (frameAffinoid U a)) F = ∑ β ∈ F.support, g (F.coeff β) * φ (frameMonomial U β) := by
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp [frameMonomial, Finsupp.prod, map_prod, map_pow]

lemma coeff_hasseTaylorSubringMap_mul_flowAffinoidMap (c : U.O) (x : U.AA) (n : ℕ) :
    PowerSeries.coeff n (hasseTaylorSubringMap U B c * flowAffinoidMap U B x) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, U.jO (PowerSeries.coeff ab.1 (hasseTaylorSubring U B c)) *
        U.jA (PowerSeries.coeff ab.2 (flowAffinoid U B x)) := by
  rw [PowerSeries.coeff_mul]
  simp [hasseTaylorSubringMap, flowAffinoidMap, PowerSeries.coeff_map]

lemma norm_coeff_hasseTaylorSubringMap_mul_sub_lt_one (c : U.O) (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (x : U.AA) (hx : ‖(x : P)‖ ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (hasseTaylorSubringMap U B c * flowAffinoidMap U B x) -
      U.jO c * U.jA (PowerSeries.coeff n (flowAffinoid U B x))‖ < 1 := by
  classical
  have hmem : ((0 : ℕ), n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)
  rw [coeff_hasseTaylorSubringMap_mul_flowAffinoidMap, ← Finset.add_sum_erase _ _ hmem,
    coeff_zero_hasseTaylorSubring, add_sub_cancel_left]
  refine norm_sum_lt_one _ _ fun ab hab => ?_
  obtain ⟨hne, hab⟩ := Finset.mem_erase.1 hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have h1 : 0 < ab.1 := by
    rcases Nat.eq_zero_or_pos ab.1 with h | h
    · exact absurd (Prod.ext h (by simp at hab ⊢; omega)) hne
    · exact h
  refine norm_mul_lt_one_of_lt_of_le ?_ ?_
  · rw [norm_ofBoundedSeries]
    exact supNorm_coeff_hasseTaylorSubring_lt_one U B c hc _ h1
  · rw [norm_ofAdjoinRange, coe_coeff_flowAffinoid]
    exact (B.mem x _).2.trans hx

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
