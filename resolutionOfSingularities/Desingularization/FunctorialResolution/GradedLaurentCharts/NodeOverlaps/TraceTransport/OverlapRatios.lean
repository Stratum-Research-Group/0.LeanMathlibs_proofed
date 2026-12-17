import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.IdealDescent
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapSpanLift
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_inv (τ : Fin r → K) (b : K) (w : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b⁻¹ (-w) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b w)⁻¹ := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient
  rw [mul_inv, inv_pow, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun D _ => ?_
  rw [Pi.neg_apply, neg_neg, zpow_neg, inv_inv]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_mul_pow_div {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (b1 b2 b3 : K) (w1 w2 w3 : Fin r → ℤ) (N : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ (b1 * b2 ^ N * b3⁻¹) (w1 + N • w2 - w3) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b1 w1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b2 w2 ^ N * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b3 w3)⁻¹ := by
  rw [sub_eq_add_neg, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_mul hτ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_mul hτ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_pow hτ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_inv]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_normQuotient_inv (τ : Fin r → K) (b : K) (w : Fin r → ℤ) :
    (single 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b w)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse b w ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-w) := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_inv, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient]; rfl

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio (τ τ' : Fin r → K) (w : Fin r → ℤ) : K := (∏ D : Fin r, τ D ^ (-(w D))) * ∏ D : Fin r, τ' D ^ (w D)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_mul_weightsRatio {τ' : Fin r → K} (hτ' : ∀ D, τ' D ≠ 0) (τ : Fin r → K) (b : K) (w : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' b w * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio τ τ' w = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ b w := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio
  have e : (∏ D : Fin r, τ' D ^ (-(w D))) * ∏ D : Fin r, τ' D ^ (w D) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun D _ => by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (hτ' D))]
  linear_combination (b ^ 2 * ∏ D : Fin r, τ D ^ (-(w D))) * e

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_weightsRatio (τ τ' : Fin r → K) (w : Fin r → ℤ) :
    (single 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio τ τ' w) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-w) := by
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist, single_mul_single]
  congr 1
  · ext D; simp
  · simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.inv_eq_of_relations {L : Type*} [CommRing L] {h iH Se tm q iQ : L} (E1 : h * iH = 1) (E2 : q = h ^ 2 * tm * Se)
    (E3 : q * iQ = 1) : iH = h * Se * tm * iQ := by
  linear_combination (-iH) * E3 + (iH * iQ) * E2 + (h * Se * tm * iQ) * E1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mul_eq_of_relations {L : Type*} [CommRing L] {f iF f' iF' h e te tm q iQ : L} (N : ℕ)
    (E2 : q = h ^ 2 * tm * (e ^ 2 * te)) (E3 : q * iQ = 1) (Ee : e = f' * h ^ N * iF) (Ef : f * iF = 1)
    (Ef' : f' * iF' = 1) : f * iF' = h ^ N * e * te * (h ^ 2 * tm) * iQ := by
  linear_combination (-f * iF') * E3 + (iQ * f * iF') * E2 + (iQ * (te * h ^ 2 * tm * e) * f * iF') * Ee +
    (iQ * (te * h ^ 2 * tm * e) * h ^ N * f' * iF') * Ef + (iQ * (te * h ^ 2 * tm * e) * h ^ N) * Ef'

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mul_eq_of_pow_relations {L : Type*} [CommRing L] {z iF iF' f h iH yz : L} (M : ℕ) (Eyz : z * h ^ M = yz)
    (Ef : f * iF = 1) (EH : h * iH = 1) : z * iF' = (yz * iF) * (f * iF') * iH ^ M := by
  have EHM : h ^ M * iH ^ M = 1 := by rw [← mul_pow, EH, one_pow]
  linear_combination (iF * f * iF' * iH ^ M) * Eyz + (-z * iF') * Ef + (-z * iF' * f * iF) * EHM

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse (c : K) (m : Fin r → ℤ) (hc : c ≠ 0) : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]; rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_mem_traceIdeal_of_monomialInverted_eq {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hRn : IsNoetherianRing R)
    (hR' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R') (hR'n : IsNoetherianRing R') {c c' : K} {m m' : Fin r → ℤ} (hc : c ≠ 0)
    (hm : single m c ∈ R) (hc' : c' ≠ 0) (hm' : single m' c' ∈ R') (hTT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m')
    (D : Fin r) (z : R') (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R') :
    ∃ M : ℕ, ∃ y : R, y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ∧ (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m c ^ M = y := by
  have L := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddIdeal_traceIdeal_descend k K r R D c m hR hRn hc hm
  have L' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.oddIdeal_traceIdeal_descend k K r R' D c' m' hR' hR'n hc' hm'
  have h1 := L'.2.2 z hz
  have h2 : (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m := hTT ▸ h1.choose
  exact L.2.1 ⟨_, h2⟩ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_traceIdeal_congr hTT.symm D h1.choose h2 h1.choose_spec)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
