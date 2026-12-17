import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussNormContinuity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (η : SeminormPoint k K)

noncomputable abbrev evalVars (P : MvPolynomial ι K) : K' := MvPolynomial.eval₂ (i : K →+* K') v P

variable {i v η}

theorem exists_eq_evalVars_div_of_mem_support {c : ι → ℝ} {ζ : SeminormPoint k K'} (hc : ∀ a, 0 < c a) (hG : IsGaussExtension i v c η ζ) {x : K'} (hx : x ∈ ζ.R) :
    ∃ P Q : MvPolynomial ι K, CoeffsMem η.R P ∧ CoeffsMem η.R Q ∧ (∃ d, η.v (Q.coeff d) ≠ 0) ∧ x = evalVars i v P / evalVars i v Q := by
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hG.2.1.2 x hx
  obtain ⟨P, hP, rfl⟩ := exists_coeffsMem_eval₂_eq_of_mem_adjoin i v ha
  obtain ⟨Q, hQ, rfl⟩ := exists_coeffsMem_eval₂_eq_of_mem_adjoin i v hb
  refine ⟨P, Q, hP, hQ, ?_, rfl⟩
  have hne := toFun_ne_zero_of_isUnitIn ζ hu
  rw [(eval₂_mem_and_toFun_eq_gaussNorm hG hQ).2] at hne
  exact (gaussNorm_ne_zero_iff c η hc Q).1 hne

theorem isUnitIn_evalVars_and_toFun_div_eq {c : ι → ℝ} {ζ : SeminormPoint k K'} (hc : ∀ a, 0 < c a) (hG : IsGaussExtension i v c η ζ) {P Q : MvPolynomial ι K}
    (hP : CoeffsMem η.R P) (hQ : CoeffsMem η.R Q) (hd : ∃ d, η.v (Q.coeff d) ≠ 0) :
    IsUnitIn ζ.R (evalVars i v Q) ∧ evalVars i v P / evalVars i v Q ∈ ζ.R ∧ ζ.v (evalVars i v P / evalVars i v Q) = gaussNorm c η P / gaussNorm c η Q := by
  have gQ := eval₂_mem_and_toFun_eq_gaussNorm hG hQ
  have gP := eval₂_mem_and_toFun_eq_gaussNorm hG hP
  have hne : gaussNorm c η Q ≠ 0 := (gaussNorm_ne_zero_iff c η hc Q).2 hd
  have hu : IsUnitIn ζ.R (evalVars i v Q) := isUnitIn_of_toFun_ne_zero ζ gQ.1 (by rw [gQ.2]; exact hne)
  have hm : evalVars i v P / evalVars i v Q ∈ ζ.R := by
    rw [div_eq_mul_inv]
    exact ζ.R.mul_mem gP.1 hu.2.2
  refine ⟨hu, hm, ?_⟩
  have e := ζ.mul _ hm _ hu.1
  rw [div_mul_cancel₀ _ hu.2.1, gP.2, gQ.2] at e
  exact eq_div_of_mul_eq hne e.symm

variable {ζ : (ι → ℝ) → SeminormPoint k K'} {S : Set (ι → ℝ)}

theorem mem_support_of_mem_support_at_radius (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c)) {c c' : ι → ℝ}
    (hc : c ∈ S) (hc' : c' ∈ S) {x : K'} (hx : x ∈ (ζ c).R) : x ∈ (ζ c').R := by
  obtain ⟨P, Q, hP, hQ, hd, rfl⟩ := exists_eq_evalVars_div_of_mem_support (hpos c hc) (hG c hc) hx
  exact (isUnitIn_evalVars_and_toFun_div_eq (hpos c' hc') (hG c' hc') hP hQ hd).2.1

theorem continuousOn_toFun_apply (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c)) (x : K') :
    ContinuousOn (fun c => (ζ c).v x) S := by
  by_cases h : ∃ c₀ ∈ S, x ∈ (ζ c₀).R
  · obtain ⟨c₀, hc₀, hx⟩ := h
    obtain ⟨P, Q, hP, hQ, hd, rfl⟩ := exists_eq_evalVars_div_of_mem_support (hpos c₀ hc₀) (hG c₀ hc₀) hx
    have hf : ContinuousOn (fun c => gaussNorm c η P / gaussNorm c η Q) S :=
      (continuous_gaussNorm η P).continuousOn.div (continuous_gaussNorm η Q).continuousOn
        (fun c hc => (gaussNorm_ne_zero_iff c η (hpos c hc) Q).2 hd)
    exact hf.congr fun c hc => (isUnitIn_evalVars_and_toFun_div_eq (hpos c hc) (hG c hc) hP hQ hd).2.2
  · push Not at h
    have h0 : ContinuousOn (fun _ : ι → ℝ => (0 : ℝ)) S := continuousOn_const
    exact h0.congr fun c hc => (ζ c).junk x (h c hc)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
