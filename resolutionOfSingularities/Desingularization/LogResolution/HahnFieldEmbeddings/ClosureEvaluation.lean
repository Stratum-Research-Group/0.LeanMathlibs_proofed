import Desingularization.LogResolution.HahnFieldEmbeddings.EvaluationAway
open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} (U : MvPolynomial (Fin N) K)

variable (v) in
structure IsAdmissible (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop where
  norm_Q : ∀ f, ‖Q f‖ = v f
  norm_c : ∀ i, ‖c i‖ ≤ 1
  norm_U : ‖evalAt Q c U‖ = 1

variable {U}

theorem IsAdmissible.evalAt_ne_zero {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsAdmissible v U Q c) : evalAt Q c U ≠ 0 := by
  intro e
  have h1 := h.norm_U
  rw [e, norm_zero] at h1
  exact zero_ne_one h1

variable {Q₀ Q Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ c c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem norm_awayLift_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) : ‖awayLift U Q c h.evalAt_ne_zero r‖ ≤ ‖awayLift U Q₀ c₀ h₀.evalAt_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_awayLift_eq_norm_evalAt U h.norm_U e, norm_awayLift_eq_norm_evalAt U h₀.norm_U e]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_isGaussPoint h.norm_c g₀ (fun f => (h₀.norm_Q f).trans (h.norm_Q f).symm) p

theorem norm_awayLift_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (r : Localization.Away U) :
    ‖awayLift U Q₁ c₁ h₁.evalAt_ne_zero r - awayLift U Q₂ c₂ h₂.evalAt_ne_zero r‖ ≤ θ * ‖awayLift U Q₀ c₀ h₀.evalAt_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_awayLift_eq_norm_evalAt U h₀.norm_U e]
  have m₁ := awayLift_mul_pow_eq_evalAt U Q₁ c₁ h₁.evalAt_ne_zero e
  have m₂ := awayLift_mul_pow_eq_evalAt U Q₂ c₂ h₂.evalAt_ne_zero e
  set a₁ := evalAt Q₁ c₁ U
  set a₂ := evalAt Q₂ c₂ U
  set j₁ := awayLift U Q₁ c₁ h₁.evalAt_ne_zero r
  set j₂ := awayLift U Q₂ c₂ h₂.evalAt_ne_zero r
  have ha₁ : a₁ ^ n ≠ 0 := pow_ne_zero _ h₁.evalAt_ne_zero
  have ha₂ : a₂ ^ n ≠ 0 := pow_ne_zero _ h₂.evalAt_ne_zero
  have hn₁ : ‖a₁ ^ n‖ = 1 := by rw [norm_pow, h₁.norm_U, one_pow]
  have hn₂ : ‖a₂ ^ n‖ = 1 := by rw [norm_pow, h₂.norm_U, one_pow]
  have ee : j₁ - j₂ = (evalAt Q₁ c₁ p - evalAt Q₂ c₂ p) / a₁ ^ n +
      evalAt Q₂ c₂ p * (a₂ ^ n - a₁ ^ n) / (a₁ ^ n * a₂ ^ n) := by
    rw [← m₁, ← m₂]; field_simp; ring
  rw [ee]
  have hp := norm_evalAt_sub_evalAt_le g₀ h₀.norm_Q h₁.norm_Q h₁.norm_c h₂.norm_c hθ hQ hc p
  have hU := norm_evalAt_sub_evalAt_le g₀ h₀.norm_Q h₁.norm_Q h₁.norm_c h₂.norm_c hθ hQ hc U
  rw [h₀.norm_U, mul_one] at hU
  have hpow : ‖a₂ ^ n - a₁ ^ n‖ ≤ θ := by
    rw [norm_sub_rev]
    exact norm_pow_sub_pow_le hθ h₁.norm_U.le h₂.norm_U.le hU n
  have h2 : ‖evalAt Q₂ c₂ p‖ ≤ ‖evalAt Q₀ c₀ p‖ :=
    Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_isGaussPoint h₂.norm_c g₀ (fun f => (h₀.norm_Q f).trans (h₂.norm_Q f).symm) p
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_div, hn₁, div_one]; exact hp
  · rw [norm_div, norm_mul, norm_mul, hn₁, hn₂, mul_one, div_one]
    nlinarith [norm_nonneg (evalAt Q₂ c₂ p), norm_nonneg (a₂ ^ n - a₁ ^ n)]

noncomputable def closureEval (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) :
    Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure _ _ (norm_awayLift_le h₀ g₀ h)

theorem closureEval_awayLift (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) :
    closureEval h₀ g₀ h ⟨awayLift U Q₀ c₀ h₀.evalAt_ne_zero r, Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure _ r⟩ = awayLift U Q c h.evalAt_ne_zero r := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_apply _ r

theorem apply_mem_rangeClosure (h₀ : IsAdmissible v U Q₀ c₀) (f : K) : Q₀ f ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) := by
  have := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  rwa [awayLift_algebraMap, evalAt_C] at this

theorem param_mem_rangeClosure (h₀ : IsAdmissible v U Q₀ c₀) (i : Fin N) : c₀ i ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) := by
  have := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  rwa [awayLift_algebraMap, evalAt_X] at this

theorem closureEval_algHom_apply (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (f : K) :
    closureEval h₀ g₀ h ⟨Q₀ f, apply_mem_rangeClosure h₀ f⟩ = Q f := by
  have := closureEval_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  simp only [awayLift_algebraMap, evalAt_C] at this
  exact this

theorem closureEval_param_apply (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (i : Fin N) :
    closureEval h₀ g₀ h ⟨c₀ i, param_mem_rangeClosure h₀ i⟩ = c i := by
  have := closureEval_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  simp only [awayLift_algebraMap, evalAt_X] at this
  exact this

theorem norm_closureEval_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) : ‖closureEval h₀ g₀ h x‖ ≤ ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.norm_extendToClosure_le _ x

theorem norm_closureEval_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    ‖closureEval h₀ g₀ h₁ x - closureEval h₀ g₀ h₂ x‖ ≤ θ * ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.norm_extendToClosure_sub_le _ _ (norm_awayLift_sub_le h₀ g₀ h₁ h₂ hθ hQ hc) x

theorem closureEval_self (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    closureEval h₀ g₀ h₀ x = x := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_self _ x

theorem continuous_closureEval (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) :
    Continuous (closureEval h₀ g₀ h) := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.continuous_extendToClosure _

theorem isAdmissible_comp_algEquiv (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (h : IsAdmissible v U Q c) :
    IsAdmissible v U ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) (fun i => g (c i)) :=
  ⟨fun f => (hg _).trans (h.norm_Q f), fun i => (hg _).trans_le (h.norm_c i), by
    have e := Desingularization.AbsorbingWords.GaussPointIsometries.map_eval₂ (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) Q c U
    have e' : ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (eval₂ (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c U)‖ = 1 := (hg _).trans h.norm_U
    rw [e] at e'
    exact e'⟩

theorem algEquiv_closureEval_eq (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    g (closureEval h₀ g₀ h x) = closureEval h₀ g₀ (isAdmissible_comp_algEquiv g hg h) x := by
  have hd : ∀ a b : Desingularization.AbsorbingWords.RealHahnSeries κ, dist (g a) (g b) ≤ ((1 : NNReal) : ℝ) * dist a b := fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg, NNReal.coe_one, one_mul]
  have hcont : Continuous (g : Desingularization.AbsorbingWords.RealHahnSeries κ → Desingularization.AbsorbingWords.RealHahnSeries κ) := (LipschitzWith.of_dist_le_mul hd).continuous
  refine Desingularization.AbsorbingWords.ContinuousExtensionToClosure.map_extendToClosure_eq (g : Desingularization.AbsorbingWords.RealHahnSeries κ →+* Desingularization.AbsorbingWords.RealHahnSeries κ) hcont _ _ (fun r => ?_) x
  refine (eq_awayLift_of_mul_pow_eq U (Q := (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) (c := fun i => g (c i))
    (h := (isAdmissible_comp_algEquiv g hg h).evalAt_ne_zero) (φ := fun r => g (awayLift U Q c h.evalAt_ne_zero r)) (fun r p n e => ?_) r)
  have := congrArg g (awayLift_mul_pow_eq_evalAt U Q c h.evalAt_ne_zero e)
  rw [map_mul, map_pow] at this
  have e1 : ∀ q, evalAt ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) (fun i => g (c i)) q = g (evalAt Q c q) :=
    fun q => (Desingularization.AbsorbingWords.GaussPointIsometries.map_eval₂ (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) Q c q).symm
  rw [e1, e1, ← this]

section
variable (R : Subring κ) (φ : R →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k κ a)

noncomputable def mapCoeffsComp (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQR : ∀ f, Q f ∈ coeffSubring R) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ where
  toRingHom := (mapCoeffs R φ).comp ((Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).codRestrict (coeffSubring R) hQR)
  commutes' a := by
    obtain ⟨hm, e⟩ := hφk a
    change mapCoeffs R φ ⟨Q (algebraMap k K a), hQR _⟩ = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) a
    have h1 : (⟨Q (algebraMap k K a), hQR _⟩ : coeffSubring R) = ⟨Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k κ a), C_mem_coeffSubring hm⟩ :=
      Subtype.ext (show Q (algebraMap k K a) = Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k κ a) by
        rw [AlgHom.commutes, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C])
    rw [h1, mapCoeffs_C R φ hm, e, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]

theorem mapCoeffsComp_apply (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQR : ∀ f, Q f ∈ coeffSubring R) (f : K) :
    mapCoeffsComp R φ hφk Q hQR f = mapCoeffs R φ ⟨Q f, hQR f⟩ := rfl

noncomputable def evalCoeffSubring (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) :
    MvPolynomial (Fin N) K →+* coeffSubring R :=
  eval₂Hom ((Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).codRestrict (coeffSubring R) hQR) fun i => ⟨c i, hcR i⟩

theorem subtype_comp_evalCoeffSubring (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) :
    (coeffSubring R).subtype.comp (evalCoeffSubring R hQR hcR) = evalAt Q c :=
  MvPolynomial.ringHom_ext (fun a => by
      simp only [evalCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]; try rfl)
    (fun i => by simp only [evalCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; try rfl)

theorem evalAt_mem_coeffSubring (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (p : MvPolynomial (Fin N) K) :
    evalAt Q c p ∈ coeffSubring R := by
  rw [← subtype_comp_evalCoeffSubring R hQR hcR]; exact (evalCoeffSubring R hQR hcR p).2

theorem mapCoeffs_evalAt (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (p : MvPolynomial (Fin N) K) :
    mapCoeffs R φ ⟨_, evalAt_mem_coeffSubring R hQR hcR p⟩ =
      evalAt (mapCoeffsComp R φ hφk Q hQR) (fun i => mapCoeffs R φ ⟨c i, hcR i⟩) p := by
  have h2 : (mapCoeffs R φ).comp (evalCoeffSubring R hQR hcR) =
      evalAt (mapCoeffsComp R φ hφk Q hQR) (fun i => mapCoeffs R φ ⟨c i, hcR i⟩) :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C, mapCoeffsComp_apply]; try rfl)
      (fun i => by simp only [evalCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; try rfl)
  rw [← h2, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (DFunLike.congr_fun (subtype_comp_evalCoeffSubring R hQR hcR) p).symm

theorem norm_mapCoeffs_of_mul_eq_one {x y : coeffSubring R} (hxy : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) * y = 1) (hx : ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ * ‖(y : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1) :
    ‖mapCoeffs R φ x‖ = ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
  have h1 := norm_mapCoeffs_le R φ x
  have h2 := norm_mapCoeffs_le R φ y
  have h3 : mapCoeffs R φ x * mapCoeffs R φ y = 1 := by
    rw [← map_mul, ← map_one (mapCoeffs R φ)]; congr 1; exact Subtype.ext hxy
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have hy : 0 < ‖(y : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
    rcases (norm_nonneg (y : Desingularization.AbsorbingWords.RealHahnSeries κ)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hx; exact absurd hx zero_ne_one
  have : ‖mapCoeffs R φ x‖ * ‖mapCoeffs R φ y‖ < ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ * ‖(y : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ :=
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hlt hy)
  linarith

theorem isAdmissible_mapCoeffs (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R) :
    IsAdmissible v U (mapCoeffsComp R φ hφk Q hQR) (fun i => mapCoeffs R φ ⟨c i, hcR i⟩) := by
  refine ⟨fun f => ?_, fun i => (norm_mapCoeffs_le R φ _).trans (h.norm_c i), ?_⟩
  · rw [mapCoeffsComp_apply, ← h.norm_Q f]
    by_cases hf : f = 0
    · subst hf; simp only [map_zero]; exact (norm_mapCoeffs_le R φ _).antisymm (by simp)
    refine norm_mapCoeffs_of_mul_eq_one R φ (y := ⟨Q f⁻¹, hQR _⟩)
      (show Q f * Q f⁻¹ = 1 by rw [← map_mul, mul_inv_cancel₀ hf, map_one]) ?_
    rw [h.norm_Q, h.norm_Q, ← map_mul, mul_inv_cancel₀ hf, map_one]
  · rw [← mapCoeffs_evalAt R φ hφk hQR hcR U]
    refine (norm_mapCoeffs_of_mul_eq_one R φ (x := ⟨_, evalAt_mem_coeffSubring R hQR hcR U⟩) (y := ⟨_, hUR⟩)
      (mul_inv_cancel₀ h.evalAt_ne_zero) ?_).trans h.norm_U
    change ‖evalAt Q c U‖ * ‖(evalAt Q c U)⁻¹‖ = 1
    rw [norm_inv, h.norm_U, inv_one, one_mul]

theorem awayLift_mem_coeffSubring (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R) (r : Localization.Away U) : awayLift U Q c h.evalAt_ne_zero r ∈ coeffSubring R := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := awayLift_mul_pow_eq_evalAt U Q c h.evalAt_ne_zero e
  have h2 : awayLift U Q c h.evalAt_ne_zero r = evalAt Q c p * (evalAt Q c U)⁻¹ ^ n := by
    rw [← h1, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ h.evalAt_ne_zero)]
  rw [h2]
  exact (coeffSubring R).mul_mem (evalAt_mem_coeffSubring R hQR hcR p) ((coeffSubring R).pow_mem hUR n)

theorem mapCoeffs_awayLift (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R) (r : Localization.Away U) :
    mapCoeffs R φ ⟨_, awayLift_mem_coeffSubring R h hQR hcR hUR r⟩ =
      awayLift U _ _ (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR).evalAt_ne_zero r := by
  refine eq_awayLift_of_mul_pow_eq U (φ := fun r => mapCoeffs R φ ⟨_, awayLift_mem_coeffSubring R h hQR hcR hUR r⟩)
    (fun r p n e => ?_) r
  rw [← mapCoeffs_evalAt R φ hφk hQR hcR p, ← mapCoeffs_evalAt R φ hφk hQR hcR U, ← map_pow, ← map_mul]
  congr 1
  exact Subtype.ext (awayLift_mul_pow_eq_evalAt U Q c h.evalAt_ne_zero e)

theorem closureEval_mem_coeffSubring (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) : closureEval h₀ g₀ h x ∈ coeffSubring R :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_mem (isClosed_coeffSubring R) _ (awayLift_mem_coeffSubring R h hQR hcR hUR) x

theorem mapCoeffs_closureEval (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    mapCoeffs R φ ⟨_, closureEval_mem_coeffSubring R h₀ g₀ h hQR hcR hUR x⟩ =
      closureEval h₀ g₀ (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) x := by
  refine Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure_induction (p := fun x => mapCoeffs R φ ⟨_, closureEval_mem_coeffSubring R h₀ g₀ h hQR hcR hUR x⟩ =
      closureEval h₀ g₀ (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) x)
    (isClosed_eq ((continuous_mapCoeffs R φ).comp ((continuous_closureEval h₀ g₀ h).subtype_mk _))
      (continuous_closureEval _ _ _)) (fun r => ?_) x
  have := mapCoeffs_awayLift R φ hφk h hQR hcR hUR r
  rw [closureEval_awayLift h₀ g₀ (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR), ← this]
  congr 1
  exact Subtype.ext (closureEval_awayLift h₀ g₀ h r)

end

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup
