import Desingularization.SemistableReduction.PolydiscInvariance.GaussNormContinuity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (η : Desingularization.LogRegularModels.SeminormPoint k K)

noncomputable abbrev evalAtVars (P : MvPolynomial ι K) : K' := MvPolynomial.eval₂ (i : K →+* K') v P

variable {i v η}

theorem exists_eq_evalAtVars_div_of_mem_ring {c : ι → ℝ} {ζ : Desingularization.LogRegularModels.SeminormPoint k K'} (hc : ∀ a, 0 < c a) (hG : IsGaussExtension i v c η ζ) {x : K'} (hx : x ∈ ζ.R) :
    ∃ P Q : MvPolynomial ι K, CoeffsIn η.R P ∧ CoeffsIn η.R Q ∧ (∃ d, η.v (Q.coeff d) ≠ 0) ∧ x = evalAtVars i v P / evalAtVars i v Q := by
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hG.2.1.2 x hx
  obtain ⟨P, hP, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v ha
  obtain ⟨Q, hQ, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v hb
  refine ⟨P, Q, hP, hQ, ?_, rfl⟩
  have h2 := toFun_ne_zero_of_isUnitIn ζ hu
  rw [(eval₂_mem_and_toFun_eq_gaussNorm hG hQ).2] at h2
  exact (gaussNorm_ne_zero_iff c η hc Q).1 h2

theorem toFun_evalAtVars_div_eq_gaussNorm_div {c : ι → ℝ} {ζ : Desingularization.LogRegularModels.SeminormPoint k K'} (hc : ∀ a, 0 < c a) (hG : IsGaussExtension i v c η ζ) {P Q : MvPolynomial ι K}
    (hP : CoeffsIn η.R P) (hQ : CoeffsIn η.R Q) (hd : ∃ d, η.v (Q.coeff d) ≠ 0) :
    Desingularization.LogRegularModels.IsUnitIn ζ.R (evalAtVars i v Q) ∧ evalAtVars i v P / evalAtVars i v Q ∈ ζ.R ∧ ζ.v (evalAtVars i v P / evalAtVars i v Q) = gaussNorm c η P / gaussNorm c η Q := by
  have gQ := eval₂_mem_and_toFun_eq_gaussNorm hG hQ
  have gP := eval₂_mem_and_toFun_eq_gaussNorm hG hP
  have hne : gaussNorm c η Q ≠ 0 := (gaussNorm_ne_zero_iff c η hc Q).2 hd
  have hu : Desingularization.LogRegularModels.IsUnitIn ζ.R (evalAtVars i v Q) := isUnitIn_of_toFun_ne_zero ζ gQ.1 (by rw [gQ.2]; exact hne)
  have hm : evalAtVars i v P / evalAtVars i v Q ∈ ζ.R := by
    rw [div_eq_mul_inv]
    exact ζ.R.mul_mem gP.1 hu.2.2
  refine ⟨hu, hm, ?_⟩
  have e := ζ.mul _ hm _ hu.1
  rw [div_mul_cancel₀ _ hu.2.1, gP.2, gQ.2] at e
  exact eq_div_of_mul_eq hne e.symm

variable {ζ : (ι → ℝ) → Desingularization.LogRegularModels.SeminormPoint k K'} {S : Set (ι → ℝ)}

theorem mem_ring_of_isGaussExtension (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c)) {c c' : ι → ℝ}
    (hc : c ∈ S) (hc' : c' ∈ S) {x : K'} (hx : x ∈ (ζ c).R) : x ∈ (ζ c').R := by
  obtain ⟨P, Q, hP, hQ, hd, rfl⟩ := exists_eq_evalAtVars_div_of_mem_ring (hpos c hc) (hG c hc) hx
  exact (toFun_evalAtVars_div_eq_gaussNorm_div (hpos c' hc') (hG c' hc') hP hQ hd).2.1

theorem continuousOn_toFun_of_isGaussExtension (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c)) (x : K') :
    ContinuousOn (fun c => (ζ c).v x) S := by
  by_cases h : ∃ c₀ ∈ S, x ∈ (ζ c₀).R
  · obtain ⟨c₀, hc₀, hx⟩ := h
    obtain ⟨P, Q, hP, hQ, hd, rfl⟩ := exists_eq_evalAtVars_div_of_mem_ring (hpos c₀ hc₀) (hG c₀ hc₀) hx
    have hf : ContinuousOn (fun c => gaussNorm c η P / gaussNorm c η Q) S :=
      (continuous_gaussNorm η P).continuousOn.div (continuous_gaussNorm η Q).continuousOn
        (fun c hc => (gaussNorm_ne_zero_iff c η (hpos c hc) Q).2 hd)
    exact hf.congr fun c hc => (toFun_evalAtVars_div_eq_gaussNorm_div (hpos c hc) (hG c hc) hP hQ hd).2.2
  · push Not at h
    have h0 : ContinuousOn (fun _ : ι → ℝ => (0 : ℝ)) S := continuousOn_const
    exact h0.congr fun c hc => (ζ c).junk x (h c hc)

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
