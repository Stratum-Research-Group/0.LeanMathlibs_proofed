import Desingularization.SemistableReduction.WeightedGaussCompletion.FrobeniusPowerDistance
import Desingularization.SemistableReduction.WeightedGaussCompletion.AlgebraicOverImage
import Desingularization.SemistableReduction.WeightedGaussCompletion.PerfectClosureImage
import Desingularization.SemistableReduction.WeightedGaussCompletion.ConjugateDistance
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Polynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation

theorem approxOfEmbeddingPairInvariance_of_amalgamationProperty {p : ℕ} [Fact p.Prime] (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) :
    ApproxOfEmbeddingPairInvariance.{u} p := by
  intro N _ _ _ K n z hz hz' a r r' hr hrr' hP
  obtain ⟨Ω, _, _, _, _, f, hf⟩ := hAmb N
  haveI : CharP Ω p := (f.charP_iff_charP p).1 inferInstance
  set r₂ := (r + r') / 2 with hr₂def
  have hr₂ : r < r₂ := by rw [hr₂def]; linarith
  have hr₂' : r₂ < r' := by rw [hr₂def]; linarith
  have hr₂0 : 0 ≤ r₂ := by linarith
  obtain ⟨τ, ⟨P, hP0, hPτ⟩, hτ⟩ := exists_isAlgebraicOverImage_norm_sub_lt hAm f hf K a hr hP hr₂
  set w := NormedField.valuation (K := Ω) with hw
  set F := perfectClosureIntermediateField p f K with hF
  obtain ⟨⟨E, hE⟩, hFsub, -, hE4⟩ := (Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.henselizationIsImmediateIdempotent (k := primeField p Ω) w) F
  obtain ⟨-, hEE, hdist⟩ := hE4 E hE
  have hIso : Desingularization.SemistableReduction.LocalMonomialization.IsConjugateIsometric w E := Desingularization.SemistableReduction.ImmediateExtensions.HenselizationCompletion.isConjugateIsometric_of_henselization_eq w E p hEE
  have hFE : ∀ c ∈ F, c ∈ E := fun c hc => by
    have := hFsub hc; rw [← hE] at this; exact this
  have hKE : ∀ x ∈ K, f x ∈ E := fun x hx =>
    hFE _ (map_le_perfectClosureImage p f K (Subfield.mem_map.2 ⟨x, hx, rfl⟩))
  set G := P.map (f.comp K.subtype) with hG
  have hG0 : G ≠ 0 := by
    rw [hG, Ne, Polynomial.map_eq_zero_iff (f.comp K.subtype).injective]; exact hP0
  have hint : IsIntegral E τ :=
    (Desingularization.SemistableReduction.ImmediateExtensions.RootDiscs.isIntegral_and_natDegree_minpoly_le E G hG0 (fun i => by
      rw [hG, Polynomial.coeff_map]; exact hKE _ (P.coeff i).2) τ
      (by rw [hG, Polynomial.eval_map]; exact hPτ)).1
  have hconj : ∀ τ', aeval τ' (minpoly E τ) = 0 → ‖f a - τ'‖ < r₂ := fun τ' h =>
    lt_of_le_of_lt (norm_sub_conjugate_le_max hAm E hIso f hf K hKE a hP τ τ' hint h) (max_lt hr₂ hτ)
  set R : NNReal := r₂.toNNReal with hR
  have hwR : ∀ x : Ω, w x < R ↔ ‖x‖ < r₂ := fun x => by
    rw [hw, NormedField.valuation_apply, hR, Real.lt_toNNReal_iff_coe_lt, coe_nnnorm]
  have hdE : Desingularization.SemistableReduction.LocalMonomialization.infDist w (f a) E < R := by
    by_contra hcon
    push Not at hcon
    have hcond : ∀ τ', aeval τ' (minpoly E τ) = 0 → w (f a - τ') < Desingularization.SemistableReduction.LocalMonomialization.infDist w (f a) E :=
      fun τ' h => lt_of_lt_of_le ((hwR _).2 (hconj τ' h)) hcon
    obtain ⟨j, -, -, b, hb, hlt⟩ :=
      Desingularization.SemistableReduction.ImmediateExtensions.RootDiscs.exists_pow_approx_of_roots_lt_infDist w p (isTrivialOnBase_primeField p Ω) E (f a) τ hint hcond
    set q := p ^ j with hq
    have h1 : Desingularization.SemistableReduction.LocalMonomialization.infDist w (f a ^ q) F < Desingularization.SemistableReduction.LocalMonomialization.infDist w (f a) E ^ q := by
      rw [← hdist]
      exact lt_of_le_of_lt (Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.infDist_le_valuation_sub w _ E hb) hlt
    obtain ⟨c, hc, hc'⟩ := Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.exists_valuation_sub_lt_of_infDist_lt w _ F h1
    obtain ⟨d, hd, hdq⟩ := exists_pow_char_pow_eq_of_mem_perfectClosureImage p f K hc j
    have h2 : w (f a - d) ^ q < Desingularization.SemistableReduction.LocalMonomialization.infDist w (f a) E ^ q := by
      rw [← map_pow, hq, sub_pow_char_pow, ← hq, hdq]; exact hc'
    have h3 : w (f a - d) < Desingularization.SemistableReduction.LocalMonomialization.infDist w (f a) E :=
      lt_of_pow_lt_pow_left₀ q (by simp) h2
    exact absurd (Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.infDist_le_valuation_sub w (f a) E (hFE d hd)) (not_le.2 h3)
  rw [hdist] at hdE
  obtain ⟨c, hc, hc'⟩ := Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.exists_valuation_sub_lt_of_infDist_lt w _ F hdE
  rw [hwR] at hc'
  obtain ⟨e, he⟩ := hc
  obtain ⟨κ, hκ, hκe⟩ := Subfield.mem_map.1 he
  obtain ⟨κ₀, hκ₀⟩ := exists_norm_sub_pow_le_norm_pow_char_pow_sub hz hz' e ⟨κ, hκ⟩
  refine ⟨κ₀, κ₀.2, ?_⟩
  have h4 : ‖a ^ (p ^ e) - κ‖ = ‖f a - c‖ ^ (p ^ e) := by
    rw [← hf, map_sub, map_pow, hκe, ← norm_pow, sub_pow_char_pow]
  have h5 := hκ₀ a
  rw [h4] at h5
  have h6 : ‖a - κ₀‖ ^ (p ^ e) < r₂ ^ (p ^ e) :=
    lt_of_le_of_lt h5 (pow_lt_pow_left₀ hc' (norm_nonneg _) (pow_pos (Fact.out : p.Prime).pos e).ne')
  exact (lt_of_pow_lt_pow_left₀ _ hr₂0 h6).le.trans hr₂'.le

end Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation
