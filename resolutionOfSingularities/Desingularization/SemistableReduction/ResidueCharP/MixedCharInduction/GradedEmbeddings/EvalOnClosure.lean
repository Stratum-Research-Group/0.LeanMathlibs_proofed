import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdmissibleEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField CoeffsInBaseField pointsOverValuation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible IsAdmissible.evalAt_ne_zero evalOnClosure evalOnClosure_point evalOnClosure_param map_evalOnClosure continuous_evalOnClosure evalOnClosure_awayLift evalOnClosure_mem_coeffSubring mapCoeffSubring_evalOnClosure evalOnClosure_self norm_evalOnClosure_sub_le coeffSubring mapCoeffSubring continuous_mapCoeffSubring mapCoeffSubring_eq_self isAdmissible_comp isAdmissible_mapCoeffComp evalAt evalAt_C evalAt_X evalAt_mem_coeffSubring mapCoeffSubring_evalAt evalToCoeffSubring subtype_comp_evalToCoeffSubring isClosed_coeffSubring awayLift awayLift_algebraMap norm_awayLift_le awayLift_mem_coeffSubring awayLift_mul_pow mapCoeffSubring_awayLift norm_awayLift_sub_le awayLift_unique mem_coeffSubring point_apply_mem_rangeClosure param_mem_rangeClosure norm_evalOnClosure_le norm_mapCoeffSubring_le norm_evalAt_sub_le norm_awayLift norm_mapCoeffSubring_of_mul_eq_one mapCoeffComp mapCoeffComp_apply
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {v : AbsoluteValue K ℝ} {N : ℕ} (U : MvPolynomial (Fin N) K)

variable (v) in
structure IsAdmissible (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) : Prop where
  norm_Q : ∀ f, ‖Q f‖ = v f
  norm_c : ∀ i, ‖c i‖ ≤ 1
  norm_U : ‖evalAt Q c U‖ = 1

variable {U}

theorem IsAdmissible.evalAt_ne_zero {Q : K →ₐ[k] OfResidueField κ} {c : Fin N → OfResidueField κ} (h : IsAdmissible v U Q c) : evalAt Q c U ≠ 0 := by
  intro e
  have hn := h.norm_U
  rw [e, norm_zero] at hn
  exact zero_ne_one hn

variable {Q₀ Q Q₁ Q₂ : K →ₐ[k] OfResidueField κ} {c₀ c c₁ c₂ : Fin N → OfResidueField κ}

theorem norm_localizationLift_le_of_isGaussPoint (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) : ‖localizationLift U Q c h.evalAt_ne_zero r‖ ≤ ‖localizationLift U Q₀ c₀ h₀.evalAt_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_localizationLift U h.norm_U e, norm_localizationLift U h₀.norm_U e]
  exact norm_eval₂_le_of_isGaussPoint h.norm_c g₀ (fun f => (h₀.norm_Q f).trans (h.norm_Q f).symm) p

theorem norm_localizationLift_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (r : Localization.Away U) :
    ‖localizationLift U Q₁ c₁ h₁.evalAt_ne_zero r - localizationLift U Q₂ c₂ h₂.evalAt_ne_zero r‖ ≤ θ * ‖localizationLift U Q₀ c₀ h₀.evalAt_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_localizationLift U h₀.norm_U e]
  have m₁ := localizationLift_mul_pow U Q₁ c₁ h₁.evalAt_ne_zero e
  have m₂ := localizationLift_mul_pow U Q₂ c₂ h₂.evalAt_ne_zero e
  set a₁ := evalAt Q₁ c₁ U
  set a₂ := evalAt Q₂ c₂ U
  set j₁ := localizationLift U Q₁ c₁ h₁.evalAt_ne_zero r
  set j₂ := localizationLift U Q₂ c₂ h₂.evalAt_ne_zero r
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
    rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero) →+* OfResidueField κ :=
  extendToClosure _ _ (norm_localizationLift_le_of_isGaussPoint h₀ g₀ h)

theorem evalOnClosure_localizationLift (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) :
    evalOnClosure h₀ g₀ h ⟨localizationLift U Q₀ c₀ h₀.evalAt_ne_zero r, mem_rangeClosure _ r⟩ = localizationLift U Q c h.evalAt_ne_zero r := extendToClosure_apply _ r

theorem apply_mem_rangeClosure_localizationLift (h₀ : IsAdmissible v U Q₀ c₀) (f : K) : Q₀ f ∈ rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero) := by
  have hm := mem_rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero)
    (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  rwa [localizationLift_algebraMap, evalAt_C] at hm

theorem param_mem_rangeClosure_localizationLift (h₀ : IsAdmissible v U Q₀ c₀) (i : Fin N) : c₀ i ∈ rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero) := by
  have hm := mem_rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero)
    (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  rwa [localizationLift_algebraMap, evalAt_X] at hm

theorem evalOnClosure_apply_point (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (f : K) :
    evalOnClosure h₀ g₀ h ⟨Q₀ f, apply_mem_rangeClosure_localizationLift h₀ f⟩ = Q f := by
  have hm := evalOnClosure_localizationLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  simp only [localizationLift_algebraMap, evalAt_C] at hm
  exact hm

theorem evalOnClosure_apply_params (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (i : Fin N) :
    evalOnClosure h₀ g₀ h ⟨c₀ i, param_mem_rangeClosure_localizationLift h₀ i⟩ = c i := by
  have hm := evalOnClosure_localizationLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  simp only [localizationLift_algebraMap, evalAt_X] at hm
  exact hm

theorem norm_evalOnClosure_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (x : rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero)) : ‖evalOnClosure h₀ g₀ h x‖ ≤ ‖(x : OfResidueField κ)‖ := norm_extendToClosure_le _ x

theorem norm_evalOnClosure_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (x : rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    ‖evalOnClosure h₀ g₀ h₁ x - evalOnClosure h₀ g₀ h₂ x‖ ≤ θ * ‖(x : OfResidueField κ)‖ :=
  norm_extendToClosure_sub_le _ _ (norm_localizationLift_sub_le h₀ g₀ h₁ h₂ hθ hQ hc) x

theorem evalOnClosure_self (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (x : rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    evalOnClosure h₀ g₀ h₀ x = x := extendToClosure_self _ x

theorem continuous_evalOnClosure (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) :
    Continuous (evalOnClosure h₀ g₀ h) := continuous_extendToClosure _

theorem isAdmissible_comp_isometry (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (h : IsAdmissible v U Q c) :
    IsAdmissible v U ((g : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q) (fun i => g (c i)) := by
  refine ⟨fun f => (hg _).trans (h.norm_Q f), fun i => (hg _).trans_le (h.norm_c i), ?_⟩
  have e := ResidueFieldOfClass.map_eval₂ (g : OfResidueField κ →ₐ[k] OfResidueField κ) Q c U
  have e' : ‖(g : OfResidueField κ →ₐ[k] OfResidueField κ) (eval₂ (Q : K →+* OfResidueField κ) c U)‖ = 1 :=
    (hg _).trans h.norm_U
  rw [e] at e'
  exact e'

theorem map_evalOnClosure_of_isometry (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    g (evalOnClosure h₀ g₀ h x) = evalOnClosure h₀ g₀ (isAdmissible_comp_isometry g hg h) x := by
  have hd : ∀ a b : OfResidueField κ, dist (g a) (g b) ≤ ((1 : NNReal) : ℝ) * dist a b := fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg, NNReal.coe_one, one_mul]
  have hcont : Continuous (g : OfResidueField κ → OfResidueField κ) := (LipschitzWith.of_dist_le_mul hd).continuous
  refine map_extendToClosure (g : OfResidueField κ →+* OfResidueField κ) hcont _ _ (fun r => ?_) x
  refine (localizationLift_unique U (Q := (g : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q) (c := fun i => g (c i))
    (h := (isAdmissible_comp_isometry g hg h).evalAt_ne_zero) (φ := fun r => g (localizationLift U Q c h.evalAt_ne_zero r)) (fun r p n e => ?_) r)
  have hm := congrArg g (localizationLift_mul_pow U Q c h.evalAt_ne_zero e)
  rw [map_mul, map_pow] at hm
  have e1 : ∀ q, evalAt ((g : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q) (fun i => g (c i)) q = g (evalAt Q c q) :=
    fun q => (ResidueFieldOfClass.map_eval₂ (g : OfResidueField κ →ₐ[k] OfResidueField κ) Q c q).symm
  rw [e1, e1, ← hm]

section
variable {k₀ : Type*} [Field k₀] [Algebra k₀ κ] [hT : CompatibleResidueGround k₀ k κ]
  (R : Subring κ) [IsPerfectSubring R] (φ : R →+* κ)
  (hφk : ∀ a : k₀, ∃ hm : algebraMap k₀ κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k₀ κ a)

noncomputable def mapCoeffsPoint (Q : K →ₐ[k] OfResidueField κ) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) : K →ₐ[k] OfResidueField κ where
  toRingHom := (mapCoeffsIn R φ).comp ((Q : K →+* OfResidueField κ).codRestrict (seriesWithCoeffsIn R) hQR)
  commutes' a := by
    change mapCoeffsIn R φ ⟨Q (algebraMap k K a), hQR _⟩ = algebraMap k (OfResidueField κ) a
    refine (mapCoeffsIn_eq_self R φ _ fun γ => ?_).trans (AlgHom.commutes Q a)
    have hc : (Q (algebraMap k K a)).coeff γ = (algebraMap k (OfResidueField κ) a).coeff γ := by
      rw [AlgHom.commutes]
    obtain ⟨b, hb⟩ := hT.coef a γ
    obtain ⟨hm, e⟩ := hφk b
    have h1 : (⟨(Q (algebraMap k K a)).coeff γ, mem_seriesWithCoeffsIn.1 (hQR _) γ⟩ : R) = ⟨algebraMap k₀ κ b, hm⟩ :=
      Subtype.ext (hc.trans hb.symm)
    change φ ⟨(Q (algebraMap k K a)).coeff γ, mem_seriesWithCoeffsIn.1 (hQR _) γ⟩ = (Q (algebraMap k K a)).coeff γ
    rw [h1, e, hc, hb]

theorem mapCoeffsPoint_apply (Q : K →ₐ[k] OfResidueField κ) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (f : K) :
    mapCoeffsPoint R φ hφk Q hQR f = mapCoeffsIn R φ ⟨Q f, hQR f⟩ := rfl

noncomputable def evalToSeriesIn (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) :
    MvPolynomial (Fin N) K →+* seriesWithCoeffsIn R :=
  eval₂Hom ((Q : K →+* OfResidueField κ).codRestrict (seriesWithCoeffsIn R) hQR) fun i => ⟨c i, hcR i⟩

theorem subtype_comp_evalToSeriesIn (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) :
    (seriesWithCoeffsIn R).subtype.comp (evalToSeriesIn R hQR hcR) = evalAt Q c :=
  MvPolynomial.ringHom_ext (fun a => by
      simp only [evalToSeriesIn, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]; try rfl)
    (fun i => by simp only [evalToSeriesIn, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; try rfl)

theorem evalAt_mem_seriesWithCoeffsIn (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) (p : MvPolynomial (Fin N) K) :
    evalAt Q c p ∈ seriesWithCoeffsIn R := by
  rw [← subtype_comp_evalToSeriesIn R hQR hcR]
  exact (evalToSeriesIn R hQR hcR p).2

theorem mapCoeffsIn_evalAt (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) (p : MvPolynomial (Fin N) K) :
    mapCoeffsIn R φ ⟨_, evalAt_mem_seriesWithCoeffsIn R hQR hcR p⟩ =
      evalAt (mapCoeffsPoint R φ hφk Q hQR) (fun i => mapCoeffsIn R φ ⟨c i, hcR i⟩) p := by
  have h2 : (mapCoeffsIn R φ).comp (evalToSeriesIn R hQR hcR) =
      evalAt (mapCoeffsPoint R φ hφk Q hQR) (fun i => mapCoeffsIn R φ ⟨c i, hcR i⟩) :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalToSeriesIn, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C, mapCoeffsPoint_apply]; try rfl)
      (fun i => by simp only [evalToSeriesIn, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; try rfl)
  rw [← h2, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (DFunLike.congr_fun (subtype_comp_evalToSeriesIn R hQR hcR) p).symm

theorem norm_mapCoeffsIn_eq_of_mul_eq_one {x y : seriesWithCoeffsIn R} (hxy : (x : OfResidueField κ) * y = 1) (hx : ‖(x : OfResidueField κ)‖ * ‖(y : OfResidueField κ)‖ = 1) :
    ‖mapCoeffsIn R φ x‖ = ‖(x : OfResidueField κ)‖ := by
  have h1 := norm_mapCoeffsIn_le R φ x
  have h2 := norm_mapCoeffsIn_le R φ y
  have h3 : mapCoeffsIn R φ x * mapCoeffsIn R φ y = 1 := by
    rw [← map_mul, ← map_one (mapCoeffsIn R φ)]; congr 1; exact Subtype.ext hxy
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have hy : 0 < ‖(y : OfResidueField κ)‖ := by
    rcases (norm_nonneg (y : OfResidueField κ)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hx; exact absurd hx zero_ne_one
  have hlt' : ‖mapCoeffsIn R φ x‖ * ‖mapCoeffsIn R φ y‖ < ‖(x : OfResidueField κ)‖ * ‖(y : OfResidueField κ)‖ :=
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hlt hy)
  linarith

theorem isAdmissible_mapCoeffsPoint (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAt Q c U)⁻¹ ∈ seriesWithCoeffsIn R) :
    IsAdmissible v U (mapCoeffsPoint R φ hφk Q hQR) (fun i => mapCoeffsIn R φ ⟨c i, hcR i⟩) := by
  refine ⟨fun f => ?_, fun i => (norm_mapCoeffsIn_le R φ _).trans (h.norm_c i), ?_⟩
  · rw [mapCoeffsPoint_apply, ← h.norm_Q f]
    by_cases hf : f = 0
    · subst hf; simp only [map_zero]; exact (norm_mapCoeffsIn_le R φ _).antisymm (by simp)
    refine norm_mapCoeffsIn_eq_of_mul_eq_one R φ (y := ⟨Q f⁻¹, hQR _⟩)
      (show Q f * Q f⁻¹ = 1 by rw [← map_mul, mul_inv_cancel₀ hf, map_one]) ?_
    rw [h.norm_Q, h.norm_Q, ← map_mul, mul_inv_cancel₀ hf, map_one]
  · rw [← mapCoeffsIn_evalAt R φ hφk hQR hcR U]
    refine (norm_mapCoeffsIn_eq_of_mul_eq_one R φ (x := ⟨_, evalAt_mem_seriesWithCoeffsIn R hQR hcR U⟩) (y := ⟨_, hUR⟩)
      (mul_inv_cancel₀ h.evalAt_ne_zero) ?_).trans h.norm_U
    change ‖evalAt Q c U‖ * ‖(evalAt Q c U)⁻¹‖ = 1
    rw [norm_inv, h.norm_U, inv_one, one_mul]

theorem localizationLift_mem_seriesWithCoeffsIn (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAt Q c U)⁻¹ ∈ seriesWithCoeffsIn R) (r : Localization.Away U) : localizationLift U Q c h.evalAt_ne_zero r ∈ seriesWithCoeffsIn R := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := localizationLift_mul_pow U Q c h.evalAt_ne_zero e
  have h2 : localizationLift U Q c h.evalAt_ne_zero r = evalAt Q c p * (evalAt Q c U)⁻¹ ^ n := by
    rw [← h1, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ h.evalAt_ne_zero)]
  rw [h2]
  exact (seriesWithCoeffsIn R).mul_mem (evalAt_mem_seriesWithCoeffsIn R hQR hcR p) ((seriesWithCoeffsIn R).pow_mem hUR n)

theorem mapCoeffsIn_localizationLift (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAt Q c U)⁻¹ ∈ seriesWithCoeffsIn R) (r : Localization.Away U) :
    mapCoeffsIn R φ ⟨_, localizationLift_mem_seriesWithCoeffsIn R h hQR hcR hUR r⟩ =
      localizationLift U _ _ (isAdmissible_mapCoeffsPoint R φ hφk h hQR hcR hUR).evalAt_ne_zero r := by
  refine localizationLift_unique U (φ := fun r => mapCoeffsIn R φ ⟨_, localizationLift_mem_seriesWithCoeffsIn R h hQR hcR hUR r⟩)
    (fun r p n e => ?_) r
  rw [← mapCoeffsIn_evalAt R φ hφk hQR hcR p, ← mapCoeffsIn_evalAt R φ hφk hQR hcR U, ← map_pow, ← map_mul]
  congr 1
  exact Subtype.ext (localizationLift_mul_pow U Q c h.evalAt_ne_zero e)

theorem evalOnClosure_mem_seriesWithCoeffsIn (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) (hUR : (evalAt Q c U)⁻¹ ∈ seriesWithCoeffsIn R)
    (x : rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero)) : evalOnClosure h₀ g₀ h x ∈ seriesWithCoeffsIn R :=
  extendToClosure_mem (isClosed_seriesWithCoeffsIn R) _ (localizationLift_mem_seriesWithCoeffsIn R h hQR hcR hUR) x

theorem mapCoeffsIn_evalOnClosure (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R) (hUR : (evalAt Q c U)⁻¹ ∈ seriesWithCoeffsIn R)
    (x : rangeClosure (localizationLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    mapCoeffsIn R φ ⟨_, evalOnClosure_mem_seriesWithCoeffsIn R h₀ g₀ h hQR hcR hUR x⟩ =
      evalOnClosure h₀ g₀ (isAdmissible_mapCoeffsPoint R φ hφk h hQR hcR hUR) x := by
  refine rangeClosure_induction (p := fun x => mapCoeffsIn R φ ⟨_, evalOnClosure_mem_seriesWithCoeffsIn R h₀ g₀ h hQR hcR hUR x⟩ =
      evalOnClosure h₀ g₀ (isAdmissible_mapCoeffsPoint R φ hφk h hQR hcR hUR) x)
    (isClosed_eq ((continuous_mapCoeffsIn R φ).comp ((continuous_evalOnClosure h₀ g₀ h).subtype_mk _))
      (continuous_evalOnClosure _ _ _)) (fun r => ?_) x
  have hj := mapCoeffsIn_localizationLift R φ hφk h hQR hcR hUR r
  rw [evalOnClosure_localizationLift h₀ g₀ (isAdmissible_mapCoeffsPoint R φ hφk h hQR hcR hUR), ← hj]
  congr 1
  exact Subtype.ext (evalOnClosure_localizationLift h₀ g₀ h r)

end

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
