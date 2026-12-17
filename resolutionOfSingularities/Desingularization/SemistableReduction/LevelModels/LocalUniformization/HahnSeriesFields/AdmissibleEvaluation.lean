import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EvaluationAwayLift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueIntermediateFieldMoves
open Set MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k (RealHahnSeriesField κ)]
  {v : AbsoluteValue K ℝ} {N : ℕ} (U : MvPolynomial (Fin N) K)

variable (v) in
structure IsAdmissible (Q : K →ₐ[k] RealHahnSeriesField κ) (c : Fin N → RealHahnSeriesField κ) : Prop where
  norm_Q : ∀ f, ‖Q f‖ = v f
  norm_c : ∀ i, ‖c i‖ ≤ 1
  norm_U : ‖evalAt Q c U‖ = 1

variable {U}

theorem IsAdmissible.evalAt_ne_zero {Q : K →ₐ[k] RealHahnSeriesField κ} {c : Fin N → RealHahnSeriesField κ} (h : IsAdmissible v U Q c) : evalAt Q c U ≠ 0 :=
  fun e => by
    have := h.norm_U
    rw [e, norm_zero] at this
    exact zero_ne_one this

variable {Q₀ Q Q₁ Q₂ : K →ₐ[k] RealHahnSeriesField κ} {c₀ c c₁ c₂ : Fin N → RealHahnSeriesField κ}

theorem norm_awayLift_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) : ‖awayLift U Q c h.evalAt_ne_zero r‖ ≤ ‖awayLift U Q₀ c₀ h₀.evalAt_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_awayLift U h.norm_U e, norm_awayLift U h₀.norm_U e]
  exact norm_eval₂_le_of_isGaussPoint h.norm_c g₀ (fun f => (h₀.norm_Q f).trans (h.norm_Q f).symm) p

theorem norm_awayLift_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (r : Localization.Away U) :
    ‖awayLift U Q₁ c₁ h₁.evalAt_ne_zero r - awayLift U Q₂ c₂ h₂.evalAt_ne_zero r‖ ≤ θ * ‖awayLift U Q₀ c₀ h₀.evalAt_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_awayLift U h₀.norm_U e]
  have m₁ := awayLift_mul_pow U Q₁ c₁ h₁.evalAt_ne_zero e
  have m₂ := awayLift_mul_pow U Q₂ c₂ h₂.evalAt_ne_zero e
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
  have hp := norm_evalAt_sub_le g₀ h₀.norm_Q h₁.norm_Q h₁.norm_c h₂.norm_c hθ hQ hc p
  have hU := norm_evalAt_sub_le g₀ h₀.norm_Q h₁.norm_Q h₁.norm_c h₂.norm_c hθ hQ hc U
  rw [h₀.norm_U, mul_one] at hU
  have hpow : ‖a₂ ^ n - a₁ ^ n‖ ≤ θ := by
    rw [norm_sub_rev]
    exact norm_pow_sub_pow_le hθ h₁.norm_U.le h₂.norm_U.le hU n
  have h2 : ‖evalAt Q₂ c₂ p‖ ≤ ‖evalAt Q₀ c₀ p‖ :=
    norm_eval₂_le_of_isGaussPoint h₂.norm_c g₀ (fun f => (h₀.norm_Q f).trans (h₂.norm_Q f).symm) p
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_div, hn₁, div_one]; exact hp
  · rw [norm_div, norm_mul, norm_mul, hn₁, hn₂, mul_one, div_one]
    nlinarith [norm_nonneg (evalAt Q₂ c₂ p), norm_nonneg (a₂ ^ n - a₁ ^ n)]

noncomputable def evalOnClosure (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) :
    rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) →+* RealHahnSeriesField κ :=
  extendToClosure _ _ (norm_awayLift_le h₀ g₀ h)

theorem evalOnClosure_awayLift (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) :
    evalOnClosure h₀ g₀ h ⟨awayLift U Q₀ c₀ h₀.evalAt_ne_zero r, mem_rangeClosure _ r⟩ = awayLift U Q c h.evalAt_ne_zero r := extendToClosure_apply _ r

theorem point_apply_mem_rangeClosure (h₀ : IsAdmissible v U Q₀ c₀) (f : K) : Q₀ f ∈ rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) := by
  have := mem_rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  rwa [awayLift_algebraMap, evalAt_C] at this

theorem param_mem_rangeClosure (h₀ : IsAdmissible v U Q₀ c₀) (i : Fin N) : c₀ i ∈ rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) := by
  have := mem_rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  rwa [awayLift_algebraMap, evalAt_X] at this

theorem evalOnClosure_point (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (f : K) :
    evalOnClosure h₀ g₀ h ⟨Q₀ f, point_apply_mem_rangeClosure h₀ f⟩ = Q f := by
  have := evalOnClosure_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  simp only [awayLift_algebraMap, evalAt_C] at this
  exact this

theorem evalOnClosure_param (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (i : Fin N) :
    evalOnClosure h₀ g₀ h ⟨c₀ i, param_mem_rangeClosure h₀ i⟩ = c i := by
  have := evalOnClosure_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  simp only [awayLift_algebraMap, evalAt_X] at this
  exact this

theorem norm_evalOnClosure_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (x : rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) : ‖evalOnClosure h₀ g₀ h x‖ ≤ ‖(x : RealHahnSeriesField κ)‖ := norm_extendToClosure_le _ x

theorem norm_evalOnClosure_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (x : rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    ‖evalOnClosure h₀ g₀ h₁ x - evalOnClosure h₀ g₀ h₂ x‖ ≤ θ * ‖(x : RealHahnSeriesField κ)‖ :=
  norm_extendToClosure_sub_le _ _ (norm_awayLift_sub_le h₀ g₀ h₁ h₂ hθ hQ hc) x

theorem evalOnClosure_self (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (x : rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    evalOnClosure h₀ g₀ h₀ x = x := extendToClosure_self _ x

theorem continuous_evalOnClosure (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) :
    Continuous (evalOnClosure h₀ g₀ h) := continuous_extendToClosure _

theorem isAdmissible_comp (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (h : IsAdmissible v U Q c) :
    IsAdmissible v U ((g : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q) (fun i => g (c i)) :=
  ⟨fun f => (hg _).trans (h.norm_Q f), fun i => (hg _).trans_le (h.norm_c i), by
    have e := ResidueFieldOfClass.map_eval₂ (g : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ) Q c U
    have e' : ‖(g : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ) (eval₂ (Q : K →+* RealHahnSeriesField κ) c U)‖ = 1 := (hg _).trans h.norm_U
    rw [e] at e'
    exact e'⟩

theorem map_evalOnClosure (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    g (evalOnClosure h₀ g₀ h x) = evalOnClosure h₀ g₀ (isAdmissible_comp g hg h) x := by
  have hd : ∀ a b : RealHahnSeriesField κ, dist (g a) (g b) ≤ ((1 : NNReal) : ℝ) * dist a b := fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg, NNReal.coe_one, one_mul]
  have hcont : Continuous (g : RealHahnSeriesField κ → RealHahnSeriesField κ) := (LipschitzWith.of_dist_le_mul hd).continuous
  refine map_extendToClosure (g : RealHahnSeriesField κ →+* RealHahnSeriesField κ) hcont _ _ (fun r => ?_) x
  refine (awayLift_unique U (Q := (g : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q) (c := fun i => g (c i))
    (h := (isAdmissible_comp g hg h).evalAt_ne_zero) (φ := fun r => g (awayLift U Q c h.evalAt_ne_zero r)) (fun r p n e => ?_) r)
  have := congrArg g (awayLift_mul_pow U Q c h.evalAt_ne_zero e)
  rw [map_mul, map_pow] at this
  have e1 : ∀ q, evalAt ((g : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q) (fun i => g (c i)) q = g (evalAt Q c q) :=
    fun q => (ResidueFieldOfClass.map_eval₂ (g : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ) Q c q).symm
  rw [e1, e1, ← this]

section
variable {k₀ : Type*} [Field k₀] [Algebra k₀ κ] [Algebra k₀ k] [hT : CoeffsInBaseField k₀ k κ]
  (R : Subring κ) (φ : R →+* κ)
  (hφk : ∀ a : k₀, ∃ hm : algebraMap k₀ κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k₀ κ a)

noncomputable def mapCoeffComp (Q : K →ₐ[k] RealHahnSeriesField κ) (hQR : ∀ f, Q f ∈ coeffSubring R) : K →ₐ[k] RealHahnSeriesField κ where
  toRingHom := (mapCoeffSubring R φ).comp ((Q : K →+* RealHahnSeriesField κ).codRestrict (coeffSubring R) hQR)
  commutes' a := by
    change mapCoeffSubring R φ ⟨Q (algebraMap k K a), hQR _⟩ = algebraMap k (RealHahnSeriesField κ) a
    refine (mapCoeffSubring_eq_self R φ _ fun γ => ?_).trans (AlgHom.commutes Q a)
    have hc : (Q (algebraMap k K a)).coeff γ = (algebraMap k (RealHahnSeriesField κ) a).coeff γ := by
      rw [AlgHom.commutes]
    obtain ⟨b, hb⟩ := hT.coef a γ
    obtain ⟨hm, e⟩ := hφk b
    have h1 : (⟨(Q (algebraMap k K a)).coeff γ, mem_coeffSubring.1 (hQR _) γ⟩ : R) = ⟨algebraMap k₀ κ b, hm⟩ :=
      Subtype.ext (hc.trans hb.symm)
    change φ ⟨(Q (algebraMap k K a)).coeff γ, mem_coeffSubring.1 (hQR _) γ⟩ = (Q (algebraMap k K a)).coeff γ
    rw [h1, e, hc, hb]

theorem mapCoeffComp_apply (Q : K →ₐ[k] RealHahnSeriesField κ) (hQR : ∀ f, Q f ∈ coeffSubring R) (f : K) :
    mapCoeffComp R φ hφk Q hQR f = mapCoeffSubring R φ ⟨Q f, hQR f⟩ := rfl

noncomputable def evalToCoeffSubring (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) :
    MvPolynomial (Fin N) K →+* coeffSubring R :=
  eval₂Hom ((Q : K →+* RealHahnSeriesField κ).codRestrict (coeffSubring R) hQR) fun i => ⟨c i, hcR i⟩

theorem subtype_comp_evalToCoeffSubring (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) :
    (coeffSubring R).subtype.comp (evalToCoeffSubring R hQR hcR) = evalAt Q c :=
  MvPolynomial.ringHom_ext (fun a => by
      simp only [evalToCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]; try rfl)
    (fun i => by simp only [evalToCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; try rfl)

theorem evalAt_mem_coeffSubring (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (p : MvPolynomial (Fin N) K) :
    evalAt Q c p ∈ coeffSubring R := by
  rw [← subtype_comp_evalToCoeffSubring R hQR hcR]; exact (evalToCoeffSubring R hQR hcR p).2

theorem mapCoeffSubring_evalAt (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (p : MvPolynomial (Fin N) K) :
    mapCoeffSubring R φ ⟨_, evalAt_mem_coeffSubring R hQR hcR p⟩ =
      evalAt (mapCoeffComp R φ hφk Q hQR) (fun i => mapCoeffSubring R φ ⟨c i, hcR i⟩) p := by
  have h2 : (mapCoeffSubring R φ).comp (evalToCoeffSubring R hQR hcR) =
      evalAt (mapCoeffComp R φ hφk Q hQR) (fun i => mapCoeffSubring R φ ⟨c i, hcR i⟩) :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalToCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C, mapCoeffComp_apply]; try rfl)
      (fun i => by simp only [evalToCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; try rfl)
  rw [← h2, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (DFunLike.congr_fun (subtype_comp_evalToCoeffSubring R hQR hcR) p).symm

theorem norm_mapCoeffSubring_of_mul_eq_one {x y : coeffSubring R} (hxy : (x : RealHahnSeriesField κ) * y = 1) (hx : ‖(x : RealHahnSeriesField κ)‖ * ‖(y : RealHahnSeriesField κ)‖ = 1) :
    ‖mapCoeffSubring R φ x‖ = ‖(x : RealHahnSeriesField κ)‖ := by
  have h1 := norm_mapCoeffSubring_le R φ x
  have h2 := norm_mapCoeffSubring_le R φ y
  have h3 : mapCoeffSubring R φ x * mapCoeffSubring R φ y = 1 := by
    rw [← map_mul, ← map_one (mapCoeffSubring R φ)]; congr 1; exact Subtype.ext hxy
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have hy : 0 < ‖(y : RealHahnSeriesField κ)‖ := by
    rcases (norm_nonneg (y : RealHahnSeriesField κ)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hx; exact absurd hx zero_ne_one
  have : ‖mapCoeffSubring R φ x‖ * ‖mapCoeffSubring R φ y‖ < ‖(x : RealHahnSeriesField κ)‖ * ‖(y : RealHahnSeriesField κ)‖ :=
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hlt hy)
  linarith

theorem isAdmissible_mapCoeffComp (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R) :
    IsAdmissible v U (mapCoeffComp R φ hφk Q hQR) (fun i => mapCoeffSubring R φ ⟨c i, hcR i⟩) := by
  refine ⟨fun f => ?_, fun i => (norm_mapCoeffSubring_le R φ _).trans (h.norm_c i), ?_⟩
  · rw [mapCoeffComp_apply, ← h.norm_Q f]
    by_cases hf : f = 0
    · subst hf; simp only [map_zero]; exact (norm_mapCoeffSubring_le R φ _).antisymm (by simp)
    refine norm_mapCoeffSubring_of_mul_eq_one R φ (y := ⟨Q f⁻¹, hQR _⟩)
      (show Q f * Q f⁻¹ = 1 by rw [← map_mul, mul_inv_cancel₀ hf, map_one]) ?_
    rw [h.norm_Q, h.norm_Q, ← map_mul, mul_inv_cancel₀ hf, map_one]
  · rw [← mapCoeffSubring_evalAt R φ hφk hQR hcR U]
    refine (norm_mapCoeffSubring_of_mul_eq_one R φ (x := ⟨_, evalAt_mem_coeffSubring R hQR hcR U⟩) (y := ⟨_, hUR⟩)
      (mul_inv_cancel₀ h.evalAt_ne_zero) ?_).trans h.norm_U
    change ‖evalAt Q c U‖ * ‖(evalAt Q c U)⁻¹‖ = 1
    rw [norm_inv, h.norm_U, inv_one, one_mul]

theorem awayLift_mem_coeffSubring (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R) (r : Localization.Away U) : awayLift U Q c h.evalAt_ne_zero r ∈ coeffSubring R := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := awayLift_mul_pow U Q c h.evalAt_ne_zero e
  have h2 : awayLift U Q c h.evalAt_ne_zero r = evalAt Q c p * (evalAt Q c U)⁻¹ ^ n := by
    rw [← h1, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ h.evalAt_ne_zero)]
  rw [h2]
  exact (coeffSubring R).mul_mem (evalAt_mem_coeffSubring R hQR hcR p) ((coeffSubring R).pow_mem hUR n)

theorem mapCoeffSubring_awayLift (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R) (r : Localization.Away U) :
    mapCoeffSubring R φ ⟨_, awayLift_mem_coeffSubring R h hQR hcR hUR r⟩ =
      awayLift U _ _ (isAdmissible_mapCoeffComp R φ hφk h hQR hcR hUR).evalAt_ne_zero r := by
  refine awayLift_unique U (φ := fun r => mapCoeffSubring R φ ⟨_, awayLift_mem_coeffSubring R h hQR hcR hUR r⟩)
    (fun r p n e => ?_) r
  rw [← mapCoeffSubring_evalAt R φ hφk hQR hcR p, ← mapCoeffSubring_evalAt R φ hφk hQR hcR U, ← map_pow, ← map_mul]
  congr 1
  exact Subtype.ext (awayLift_mul_pow U Q c h.evalAt_ne_zero e)

theorem evalOnClosure_mem_coeffSubring (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (x : rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) : evalOnClosure h₀ g₀ h x ∈ coeffSubring R :=
  extendToClosure_mem (isClosed_coeffSubring R) _ (awayLift_mem_coeffSubring R h hQR hcR hUR) x

theorem mapCoeffSubring_evalOnClosure (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (x : rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    mapCoeffSubring R φ ⟨_, evalOnClosure_mem_coeffSubring R h₀ g₀ h hQR hcR hUR x⟩ =
      evalOnClosure h₀ g₀ (isAdmissible_mapCoeffComp R φ hφk h hQR hcR hUR) x := by
  refine rangeClosure_induction (p := fun x => mapCoeffSubring R φ ⟨_, evalOnClosure_mem_coeffSubring R h₀ g₀ h hQR hcR hUR x⟩ =
      evalOnClosure h₀ g₀ (isAdmissible_mapCoeffComp R φ hφk h hQR hcR hUR) x)
    (isClosed_eq ((continuous_mapCoeffSubring R φ).comp ((continuous_evalOnClosure h₀ g₀ h).subtype_mk _))
      (continuous_evalOnClosure _ _ _)) (fun r => ?_) x
  have := mapCoeffSubring_awayLift R φ hφk h hQR hcR hUR r
  rw [evalOnClosure_awayLift h₀ g₀ (isAdmissible_mapCoeffComp R φ hφk h hQR hcR hUR), ← this]
  congr 1
  exact Subtype.ext (evalOnClosure_awayLift h₀ g₀ h r)

end

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
