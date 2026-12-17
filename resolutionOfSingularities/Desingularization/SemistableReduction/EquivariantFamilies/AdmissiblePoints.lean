import Desingularization.SemistableReduction.EquivariantFamilies.EvalAtPoint
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} (U : MvPolynomial (Fin N) K)

variable (v) in
structure IsAdmissible (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop where
  norm_Q : ∀ f, ‖Q f‖ = v f
  norm_c : ∀ i, ‖c i‖ ≤ 1
  norm_U : ‖evalAtPoint Q c U‖ = 1

variable {U}

theorem IsAdmissible.evalAtPoint_ne_zero {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsAdmissible v U Q c) : evalAtPoint Q c U ≠ 0 := by
  intro e
  have h1 := h.norm_U
  rw [e, norm_zero] at h1
  exact zero_ne_one h1

variable {Q₀ Q Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ c c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem norm_awayLift_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) : ‖awayLift U Q c h.evalAtPoint_ne_zero r‖ ≤ ‖awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_awayLift U h.norm_U e, norm_awayLift U h₀.norm_U e]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_isGaussPoint h.norm_c g₀ (fun f => (h₀.norm_Q f).trans (h.norm_Q f).symm) p

theorem norm_awayLift_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (r : Localization.Away U) :
    ‖awayLift U Q₁ c₁ h₁.evalAtPoint_ne_zero r - awayLift U Q₂ c₂ h₂.evalAtPoint_ne_zero r‖ ≤ θ * ‖awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_awayLift U h₀.norm_U e]
  have m₁ := awayLift_mul_pow U Q₁ c₁ h₁.evalAtPoint_ne_zero e
  have m₂ := awayLift_mul_pow U Q₂ c₂ h₂.evalAtPoint_ne_zero e
  set a₁ := evalAtPoint Q₁ c₁ U
  set a₂ := evalAtPoint Q₂ c₂ U
  set j₁ := awayLift U Q₁ c₁ h₁.evalAtPoint_ne_zero r
  set j₂ := awayLift U Q₂ c₂ h₂.evalAtPoint_ne_zero r
  have ha₁ : a₁ ^ n ≠ 0 := pow_ne_zero _ h₁.evalAtPoint_ne_zero
  have ha₂ : a₂ ^ n ≠ 0 := pow_ne_zero _ h₂.evalAtPoint_ne_zero
  have hn₁ : ‖a₁ ^ n‖ = 1 := by rw [norm_pow, h₁.norm_U, one_pow]
  have hn₂ : ‖a₂ ^ n‖ = 1 := by rw [norm_pow, h₂.norm_U, one_pow]
  have ee : j₁ - j₂ = (evalAtPoint Q₁ c₁ p - evalAtPoint Q₂ c₂ p) / a₁ ^ n +
      evalAtPoint Q₂ c₂ p * (a₂ ^ n - a₁ ^ n) / (a₁ ^ n * a₂ ^ n) := by
    rw [← m₁, ← m₂]; field_simp; ring
  rw [ee]
  have hp := norm_evalAtPoint_sub_le g₀ h₀.norm_Q h₁.norm_Q h₁.norm_c h₂.norm_c hθ hQ hc p
  have hU := norm_evalAtPoint_sub_le g₀ h₀.norm_Q h₁.norm_Q h₁.norm_c h₂.norm_c hθ hQ hc U
  rw [h₀.norm_U, mul_one] at hU
  have hpow : ‖a₂ ^ n - a₁ ^ n‖ ≤ θ := by
    rw [norm_sub_rev]
    exact norm_pow_sub_pow_le hθ h₁.norm_U.le h₂.norm_U.le hU n
  have h2 : ‖evalAtPoint Q₂ c₂ p‖ ≤ ‖evalAtPoint Q₀ c₀ p‖ :=
    Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_isGaussPoint h₂.norm_c g₀ (fun f => (h₀.norm_Q f).trans (h₂.norm_Q f).symm) p
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_div, hn₁, div_one]; exact hp
  · rw [norm_div, norm_mul, norm_mul, hn₁, hn₂, mul_one, div_one]
    nlinarith [norm_nonneg (evalAtPoint Q₂ c₂ p), norm_nonneg (a₂ ^ n - a₁ ^ n)]

noncomputable def evalOnClosure (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) :
    Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero) →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure _ _ (norm_awayLift_le h₀ g₀ h)

theorem evalOnClosure_awayLift (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) :
    evalOnClosure h₀ g₀ h ⟨awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero r, Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure _ r⟩ = awayLift U Q c h.evalAtPoint_ne_zero r := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_apply _ r

theorem apply_mem_rangeClosure (h₀ : IsAdmissible v U Q₀ c₀) (f : K) : Q₀ f ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero) := by
  have := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero) (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  rwa [awayLift_algebraMap, evalAtPoint_C] at this

theorem parameter_mem_rangeClosure (h₀ : IsAdmissible v U Q₀ c₀) (i : Fin N) : c₀ i ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero) := by
  have := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero) (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  rwa [awayLift_algebraMap, evalAtPoint_X] at this

theorem evalOnClosure_algHom (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (f : K) :
    evalOnClosure h₀ g₀ h ⟨Q₀ f, apply_mem_rangeClosure h₀ f⟩ = Q f := by
  have := evalOnClosure_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  simp only [awayLift_algebraMap, evalAtPoint_C] at this
  exact this

theorem evalOnClosure_coord (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (i : Fin N) :
    evalOnClosure h₀ g₀ h ⟨c₀ i, parameter_mem_rangeClosure h₀ i⟩ = c i := by
  have := evalOnClosure_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  simp only [awayLift_algebraMap, evalAtPoint_X] at this
  exact this

theorem norm_evalOnClosure_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero)) : ‖evalOnClosure h₀ g₀ h x‖ ≤ ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.norm_extendToClosure_le _ x

theorem norm_evalOnClosure_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero)) :
    ‖evalOnClosure h₀ g₀ h₁ x - evalOnClosure h₀ g₀ h₂ x‖ ≤ θ * ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.norm_extendToClosure_sub_le _ _ (norm_awayLift_sub_le h₀ g₀ h₁ h₂ hθ hQ hc) x

theorem evalOnClosure_self (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero)) :
    evalOnClosure h₀ g₀ h₀ x = x := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_self _ x

theorem continuous_evalOnClosure (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) :
    Continuous (evalOnClosure h₀ g₀ h) := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.continuous_extendToClosure _

theorem isAdmissible_algEquiv_comp (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (h : IsAdmissible v U Q c) :
    IsAdmissible v U ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) (fun i => g (c i)) :=
  ⟨fun f => (hg _).trans (h.norm_Q f), fun i => (hg _).trans_le (h.norm_c i), by
    have e := Desingularization.AbsorbingWords.GaussPointIsometries.map_eval₂ (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) Q c U
    have e' : ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (eval₂ (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c U)‖ = 1 := (hg _).trans h.norm_U
    rw [e] at e'
    exact e'⟩

theorem evalOnClosure_comp (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero)) :
    g (evalOnClosure h₀ g₀ h x) = evalOnClosure h₀ g₀ (isAdmissible_algEquiv_comp g hg h) x := by
  have hd : ∀ a b : Desingularization.AbsorbingWords.RealHahnSeries κ, dist (g a) (g b) ≤ ((1 : NNReal) : ℝ) * dist a b := fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg, NNReal.coe_one, one_mul]
  have hcont : Continuous (g : Desingularization.AbsorbingWords.RealHahnSeries κ → Desingularization.AbsorbingWords.RealHahnSeries κ) := (LipschitzWith.of_dist_le_mul hd).continuous
  refine Desingularization.AbsorbingWords.ContinuousExtensionToClosure.map_extendToClosure_eq (g : Desingularization.AbsorbingWords.RealHahnSeries κ →+* Desingularization.AbsorbingWords.RealHahnSeries κ) hcont _ _ (fun r => ?_) x
  refine (eq_awayLift U (Q := (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) (c := fun i => g (c i))
    (h := (isAdmissible_algEquiv_comp g hg h).evalAtPoint_ne_zero) (φ := fun r => g (awayLift U Q c h.evalAtPoint_ne_zero r)) (fun r p n e => ?_) r)
  have := congrArg g (awayLift_mul_pow U Q c h.evalAtPoint_ne_zero e)
  rw [map_mul, map_pow] at this
  have e1 : ∀ q, evalAtPoint ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) (fun i => g (c i)) q = g (evalAtPoint Q c q) :=
    fun q => (Desingularization.AbsorbingWords.GaussPointIsometries.map_eval₂ (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) Q c q).symm
  rw [e1, e1, ← this]

section
variable (R : Subring κ) (φ : R →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k κ a)

noncomputable def mapCoeffsComp (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ where
  toRingHom := (mapCoeffsOfSubring R φ).comp ((Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).codRestrict (seriesWithCoeffsIn R) hQR)
  commutes' a := by
    obtain ⟨hm, e⟩ := hφk a
    change mapCoeffsOfSubring R φ ⟨Q (algebraMap k K a), hQR _⟩ = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) a
    have h1 : (⟨Q (algebraMap k K a), hQR _⟩ : seriesWithCoeffsIn R) = ⟨Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k κ a), C_mem_seriesWithCoeffsIn hm⟩ :=
      Subtype.ext (show Q (algebraMap k K a) = Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k κ a) by
        rw [AlgHom.commutes, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C])
    rw [h1, mapCoeffsOfSubring_C R φ hm, e, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]

theorem mapCoeffsComp_apply (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (f : K) :
    mapCoeffsComp R φ hφk Q hQR f = mapCoeffsOfSubring R φ ⟨Q f, hQR f⟩ := rfl

noncomputable def evalIntoSeriesWithCoeffs (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) :
    MvPolynomial (Fin N) K →+* seriesWithCoeffsIn R :=
  eval₂Hom ((Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).codRestrict (seriesWithCoeffsIn R) hQR) fun i => ⟨c i, hcR i⟩

theorem subtype_comp_evalIntoSeriesWithCoeffs (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) :
    (seriesWithCoeffsIn R).subtype.comp (evalIntoSeriesWithCoeffs R hQR hcR) = evalAtPoint Q c :=
  MvPolynomial.ringHom_ext (fun a => by
      simp only [evalIntoSeriesWithCoeffs, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAtPoint_C]; try rfl)
    (fun i => by simp only [evalIntoSeriesWithCoeffs, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAtPoint_X]; try rfl)

theorem evalAtPoint_mem_seriesWithCoeffsIn (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) (p : MvPolynomial (Fin N) K) :
    evalAtPoint Q c p ∈ seriesWithCoeffsIn R := by
  rw [← subtype_comp_evalIntoSeriesWithCoeffs R hQR hcR]; exact (evalIntoSeriesWithCoeffs R hQR hcR p).2

theorem mapCoeffsOfSubring_evalAtPoint (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) (p : MvPolynomial (Fin N) K) :
    mapCoeffsOfSubring R φ ⟨_, evalAtPoint_mem_seriesWithCoeffsIn R hQR hcR p⟩ =
      evalAtPoint (mapCoeffsComp R φ hφk Q hQR) (fun i => mapCoeffsOfSubring R φ ⟨c i, hcR i⟩) p := by
  have h2 : (mapCoeffsOfSubring R φ).comp (evalIntoSeriesWithCoeffs R hQR hcR) =
      evalAtPoint (mapCoeffsComp R φ hφk Q hQR) (fun i => mapCoeffsOfSubring R φ ⟨c i, hcR i⟩) :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalIntoSeriesWithCoeffs, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAtPoint_C, mapCoeffsComp_apply]; try rfl)
      (fun i => by simp only [evalIntoSeriesWithCoeffs, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAtPoint_X]; try rfl)
  rw [← h2, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (DFunLike.congr_fun (subtype_comp_evalIntoSeriesWithCoeffs R hQR hcR) p).symm

theorem norm_mapCoeffsOfSubring_of_mul_eq_one {x y : seriesWithCoeffsIn R} (hxy : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) * y = 1) (hx : ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ * ‖(y : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1) :
    ‖mapCoeffsOfSubring R φ x‖ = ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
  have h1 := norm_mapCoeffsOfSubring_le R φ x
  have h2 := norm_mapCoeffsOfSubring_le R φ y
  have h3 : mapCoeffsOfSubring R φ x * mapCoeffsOfSubring R φ y = 1 := by
    rw [← map_mul, ← map_one (mapCoeffsOfSubring R φ)]; congr 1; exact Subtype.ext hxy
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have hy : 0 < ‖(y : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
    rcases (norm_nonneg (y : Desingularization.AbsorbingWords.RealHahnSeries κ)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hx; exact absurd hx zero_ne_one
  have : ‖mapCoeffsOfSubring R φ x‖ * ‖mapCoeffsOfSubring R φ y‖ < ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ * ‖(y : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ :=
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hlt hy)
  linarith

theorem isAdmissible_mapCoeffsComp (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAtPoint Q c U)⁻¹ ∈ seriesWithCoeffsIn R) :
    IsAdmissible v U (mapCoeffsComp R φ hφk Q hQR) (fun i => mapCoeffsOfSubring R φ ⟨c i, hcR i⟩) := by
  refine ⟨fun f => ?_, fun i => (norm_mapCoeffsOfSubring_le R φ _).trans (h.norm_c i), ?_⟩
  · rw [mapCoeffsComp_apply, ← h.norm_Q f]
    by_cases hf : f = 0
    · subst hf; simp only [map_zero]; exact (norm_mapCoeffsOfSubring_le R φ _).antisymm (by simp)
    refine norm_mapCoeffsOfSubring_of_mul_eq_one R φ (y := ⟨Q f⁻¹, hQR _⟩)
      (show Q f * Q f⁻¹ = 1 by rw [← map_mul, mul_inv_cancel₀ hf, map_one]) ?_
    rw [h.norm_Q, h.norm_Q, ← map_mul, mul_inv_cancel₀ hf, map_one]
  · rw [← mapCoeffsOfSubring_evalAtPoint R φ hφk hQR hcR U]
    refine (norm_mapCoeffsOfSubring_of_mul_eq_one R φ (x := ⟨_, evalAtPoint_mem_seriesWithCoeffsIn R hQR hcR U⟩) (y := ⟨_, hUR⟩)
      (mul_inv_cancel₀ h.evalAtPoint_ne_zero) ?_).trans h.norm_U
    change ‖evalAtPoint Q c U‖ * ‖(evalAtPoint Q c U)⁻¹‖ = 1
    rw [norm_inv, h.norm_U, inv_one, one_mul]

theorem awayLift_mem_seriesWithCoeffsIn (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAtPoint Q c U)⁻¹ ∈ seriesWithCoeffsIn R) (r : Localization.Away U) : awayLift U Q c h.evalAtPoint_ne_zero r ∈ seriesWithCoeffsIn R := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := awayLift_mul_pow U Q c h.evalAtPoint_ne_zero e
  have h2 : awayLift U Q c h.evalAtPoint_ne_zero r = evalAtPoint Q c p * (evalAtPoint Q c U)⁻¹ ^ n := by
    rw [← h1, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ h.evalAtPoint_ne_zero)]
  rw [h2]
  exact (seriesWithCoeffsIn R).mul_mem (evalAtPoint_mem_seriesWithCoeffsIn R hQR hcR p) ((seriesWithCoeffsIn R).pow_mem hUR n)

theorem mapCoeffsOfSubring_awayLift (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAtPoint Q c U)⁻¹ ∈ seriesWithCoeffsIn R) (r : Localization.Away U) :
    mapCoeffsOfSubring R φ ⟨_, awayLift_mem_seriesWithCoeffsIn R h hQR hcR hUR r⟩ =
      awayLift U _ _ (isAdmissible_mapCoeffsComp R φ hφk h hQR hcR hUR).evalAtPoint_ne_zero r := by
  refine eq_awayLift U (φ := fun r => mapCoeffsOfSubring R φ ⟨_, awayLift_mem_seriesWithCoeffsIn R h hQR hcR hUR r⟩)
    (fun r p n e => ?_) r
  rw [← mapCoeffsOfSubring_evalAtPoint R φ hφk hQR hcR p, ← mapCoeffsOfSubring_evalAtPoint R φ hφk hQR hcR U, ← map_pow, ← map_mul]
  congr 1
  exact Subtype.ext (awayLift_mul_pow U Q c h.evalAtPoint_ne_zero e)

theorem evalOnClosure_mem_seriesWithCoeffsIn (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) (hUR : (evalAtPoint Q c U)⁻¹ ∈ seriesWithCoeffsIn R)
    (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero)) : evalOnClosure h₀ g₀ h x ∈ seriesWithCoeffsIn R :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_mem (isClosed_seriesWithCoeffsIn R) _ (awayLift_mem_seriesWithCoeffsIn R h hQR hcR hUR) x

theorem mapCoeffsOfSubring_evalOnClosure (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) (hUR : (evalAtPoint Q c U)⁻¹ ∈ seriesWithCoeffsIn R)
    (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAtPoint_ne_zero)) :
    mapCoeffsOfSubring R φ ⟨_, evalOnClosure_mem_seriesWithCoeffsIn R h₀ g₀ h hQR hcR hUR x⟩ =
      evalOnClosure h₀ g₀ (isAdmissible_mapCoeffsComp R φ hφk h hQR hcR hUR) x := by
  refine Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure_induction (p := fun x => mapCoeffsOfSubring R φ ⟨_, evalOnClosure_mem_seriesWithCoeffsIn R h₀ g₀ h hQR hcR hUR x⟩ =
      evalOnClosure h₀ g₀ (isAdmissible_mapCoeffsComp R φ hφk h hQR hcR hUR) x)
    (isClosed_eq ((continuous_mapCoeffsOfSubring R φ).comp ((continuous_evalOnClosure h₀ g₀ h).subtype_mk _))
      (continuous_evalOnClosure _ _ _)) (fun r => ?_) x
  have := mapCoeffsOfSubring_awayLift R φ hφk h hQR hcR hUR r
  rw [evalOnClosure_awayLift h₀ g₀ (isAdmissible_mapCoeffsComp R φ hφk h hQR hcR hUR), ← this]
  congr 1
  exact Subtype.ext (evalOnClosure_awayLift h₀ g₀ h r)

end

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
