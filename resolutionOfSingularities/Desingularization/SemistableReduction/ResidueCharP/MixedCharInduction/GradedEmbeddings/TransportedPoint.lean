import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TransformedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_sub RealHahnSeriesField.norm_lt_exp_iff RealHahnSeriesField.norm_of_ne_zero CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible BaseData evalOnClosure evalOnClosure_point map_evalOnClosure evalOnClosure_mem_coeffSubring mapCoeffSubring_evalOnClosure evalOnClosure_self norm_evalOnClosure_sub_le coeffSubring isAdmissible_comp isAdmissible_mapCoeffComp evalAt inv_mem_coeffSubring awayLift order_eq_and_coeff_order_eq_of_norm_sub_lt point_apply_mem_rangeClosure norm_evalOnClosure_le mapCoeffComp mapCoeffComp_apply
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

theorem order_eq_and_leadingCoeff_eq_of_norm_sub_lt {κ : Type*} [Field κ] [TeichmullerSeries.Parameters κ] {x y : OfResidueField κ} (h : ‖x - y‖ < ‖y‖) :
    x.order = y.order ∧ x.coeff x.order = y.coeff y.order := by
  have hy : y ≠ 0 := by
    rintro rfl; simp only [sub_zero, norm_zero] at h; exact (norm_nonneg _).not_gt h
  have hn : ‖x‖ = ‖y‖ := norm_eq_of_norm_sub_lt h
  have hx : x ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 hy
  have ho : x.order = y.order := by
    rw [TeichmullerSeries.norm_eq_exp_neg_order hx, TeichmullerSeries.norm_eq_exp_neg_order hy] at hn
    have := Real.exp_injective hn
    linarith
  refine ⟨ho, ?_⟩
  rw [TeichmullerSeries.norm_eq_exp_neg_order hy] at h
  rw [ho, TeichmullerSeries.norm_sub_lt_exp_neg_iff.1 h y.order le_rfl]

section
variable (k : Type*) {K : Type*} (κ : Type*) [Field k] [Field K] [Algebra k K] [Field κ] [TeichmullerSeries.Parameters κ]
  [Algebra k (OfResidueField κ)] (v : AbsoluteValue K ℝ) {N : ℕ} (U : MvPolynomial (Fin N) K)

structure BaseData where
  P₀ : K →ₐ[k] OfResidueField κ
  c₀ : Fin N → OfResidueField κ
  adm : IsAdmissible v U P₀ c₀
  gauss : IsGaussPoint P₀ c₀
  W₀ : K →ₐ[k] OfResidueField κ
  sg : HasSameLeadingTerms P₀ W₀
  frac : ∀ z : K, ∃ a b : K, W₀ a ∈ rangeClosure (localizationLift U P₀ c₀ adm.evalAt_ne_zero) ∧ W₀ b ∈ rangeClosure (localizationLift U P₀ c₀ adm.evalAt_ne_zero) ∧
    b ≠ 0 ∧ z = a / b

namespace BaseData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_sub RealHahnSeriesField.norm_lt_exp_iff RealHahnSeriesField.norm_of_ne_zero CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible BaseData evalOnClosure evalOnClosure_point map_evalOnClosure evalOnClosure_mem_coeffSubring mapCoeffSubring_evalOnClosure evalOnClosure_self norm_evalOnClosure_sub_le coeffSubring isAdmissible_comp isAdmissible_mapCoeffComp evalAt inv_mem_coeffSubring awayLift order_eq_and_coeff_order_eq_of_norm_sub_lt point_apply_mem_rangeClosure norm_evalOnClosure_le mapCoeffComp mapCoeffComp_apply
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure.BaseData hiding comapClosure admissibleSubring transformedPoint transformedPoint_of_mem_comapClosure comp_transformedPoint exists_mul_leadingCoeff_transformedPoint_eq_one transformedPoint_mem_coeffSubring norm_transformedPoint_sub_le norm_transformedPoint mapCoeffComp_transformedPoint hasSameLeadingTerms_transformedPoint transformedPoint_admissible ringHom_eq_of_eqOn_comapClosure preimageRingHom preimageRingHom_apply norm_preimageRingHom_sub_lt preimageRingHom_injective algebraMap_mem_comapClosure
variable {k κ v U} (B : BaseData k κ v U)

noncomputable abbrev closure : Subring (OfResidueField κ) := rangeClosure (localizationLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero)

noncomputable def comapClosure : Subring K := B.closure.comap (B.W₀ : K →+* OfResidueField κ)

noncomputable instance instIsFractionRingComapClosure : IsFractionRing B.comapClosure K :=
  isFractionRing_of_forall_eq_div _ fun z => by
    obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
    exact ⟨a, ha, b, hb, hb0, rfl⟩

variable {Q Q₁ Q₂ : K →ₐ[k] OfResidueField κ} {c c₁ c₂ : Fin N → OfResidueField κ}

noncomputable def evalOnComap (h : IsAdmissible v U Q c) : B.comapClosure →+* OfResidueField κ :=
  (evalOnClosure B.adm B.gauss h).comp ((B.W₀ : K →+* OfResidueField κ).restrict B.comapClosure B.closure fun _ hx => hx)

theorem evalOnComap_apply (h : IsAdmissible v U Q c) (f : B.comapClosure) :
    B.evalOnComap h f = evalOnClosure B.adm B.gauss h ⟨B.W₀ f, f.2⟩ := rfl

theorem norm_evalOnComap_sub_lt (h : IsAdmissible v U Q c) (f : B.comapClosure) (hf : (f : K) ≠ 0) :
    ‖B.evalOnComap h f - Q f‖ < ‖Q f‖ := by
  have e := evalOnClosure_apply_point B.adm B.gauss h (f : K)
  calc ‖B.evalOnComap h f - Q f‖ = ‖evalOnClosure B.adm B.gauss h (⟨B.W₀ f, f.2⟩ - ⟨B.P₀ f, apply_mem_rangeClosure_localizationLift B.adm _⟩)‖ := by
        rw [map_sub, e]; rfl
    _ ≤ ‖B.W₀ f - B.P₀ f‖ := norm_evalOnClosure_le B.adm B.gauss h _
    _ < ‖B.P₀ f‖ := B.sg f hf
    _ = ‖Q f‖ := by rw [h.norm_Q, B.adm.norm_Q]

theorem evalOnComap_injective (h : IsAdmissible v U Q c) : Function.Injective (B.evalOnComap h) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra h0
  have h0' : (f : K) ≠ 0 := fun e => h0 (Subtype.ext e)
  have := B.norm_evalOnComap_sub_lt h f h0'
  rw [hf, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

theorem algebraMap_mem_comapClosure (a : k) : algebraMap k K a ∈ B.comapClosure := by
  change B.W₀ (algebraMap k K a) ∈ B.closure
  rw [AlgHom.commutes, ← B.P₀.commutes]
  exact apply_mem_rangeClosure_localizationLift B.adm _

noncomputable def transportedPoint (h : IsAdmissible v U Q c) : K →ₐ[k] OfResidueField κ :=
  { IsFractionRing.lift (B.evalOnComap_injective h) with
    commutes' := fun a => by
      change IsFractionRing.lift (B.evalOnComap_injective h) (algebraMap B.comapClosure K ⟨_, B.algebraMap_mem_comapClosure a⟩) = _
      rw [IsFractionRing.lift_algebraMap, evalOnComap_apply]
      have e : (⟨B.W₀ (algebraMap k K a), B.algebraMap_mem_comapClosure a⟩ : B.closure) =
          ⟨B.P₀ (algebraMap k K a), apply_mem_rangeClosure_localizationLift B.adm _⟩ :=
        Subtype.ext (show B.W₀ (algebraMap k K a) = B.P₀ (algebraMap k K a) by
          rw [AlgHom.commutes, AlgHom.commutes])
      rw [e, evalOnClosure_apply_point, AlgHom.commutes] }

theorem transportedPoint_of_mem_comapClosure (h : IsAdmissible v U Q c) (f : K) (hf : f ∈ B.comapClosure) :
    B.transportedPoint h f = evalOnClosure B.adm B.gauss h ⟨B.W₀ f, hf⟩ :=
  IsFractionRing.lift_algebraMap (B.evalOnComap_injective h) ⟨f, hf⟩

theorem ringHom_eq_of_eqOn_comapClosure {φ₁ φ₂ : K →+* OfResidueField κ} (hφ : ∀ f ∈ B.comapClosure, φ₁ f = φ₂ f) (z : K) : φ₁ z = φ₂ z := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  rw [map_div₀, map_div₀, hφ a ha, hφ b hb]

theorem hasSameLeadingTerms_transportedPoint (h : IsAdmissible v U Q c) : HasSameLeadingTerms Q (B.transportedPoint h) := fun z hz => by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  have ha0 : a ≠ 0 := by rintro rfl; exact hz (zero_div b)
  rw [map_div₀, map_div₀]
  refine norm_div_sub_div_lt ?_ ?_
  · rw [B.transportedPoint_of_mem_comapClosure h a ha]; exact B.norm_evalOnComap_sub_lt h ⟨a, ha⟩ ha0
  · rw [B.transportedPoint_of_mem_comapClosure h b hb]; exact B.norm_evalOnComap_sub_lt h ⟨b, hb⟩ hb0

theorem norm_transportedPoint (h : IsAdmissible v U Q c) (f : K) : ‖B.transportedPoint h f‖ = v f :=
  ((B.hasSameLeadingTerms_transportedPoint h).norm_eq f).trans (h.norm_Q f)

theorem norm_transportedPoint_sub_le (h₁ : IsAdmissible v U Q₁ c₁) (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ)
    (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f) (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (z : K) :
    ‖B.transportedPoint h₁ z - B.transportedPoint h₂ z‖ ≤ θ * ‖B.transportedPoint h₂ z‖ := by
  have key : ∀ f ∈ B.comapClosure, ‖B.transportedPoint h₁ f - B.transportedPoint h₂ f‖ ≤ θ * ‖B.transportedPoint h₂ f‖ := fun f hf => by
    have e1 := B.transportedPoint_of_mem_comapClosure h₁ f hf
    have e2 := B.transportedPoint_of_mem_comapClosure h₂ f hf
    have hn : ‖B.transportedPoint h₂ f‖ = ‖B.W₀ f‖ := by rw [B.norm_transportedPoint, ← B.adm.norm_Q, B.sg.norm_eq]
    calc ‖B.transportedPoint h₁ f - B.transportedPoint h₂ f‖ = ‖evalOnClosure B.adm B.gauss h₁ ⟨B.W₀ f, hf⟩ -
          evalOnClosure B.adm B.gauss h₂ ⟨B.W₀ f, hf⟩‖ := by rw [e1, e2]
      _ ≤ θ * ‖B.W₀ f‖ := norm_evalOnClosure_sub_le B.adm B.gauss h₁ h₂ hθ hQ hc ⟨B.W₀ f, hf⟩
      _ = θ * ‖B.transportedPoint h₂ f‖ := by rw [hn]
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  simp only [map_div₀]
  exact norm_div_sub_div_le hθ (key a ha) (key b hb) (by rw [B.norm_transportedPoint, B.norm_transportedPoint])

theorem transportedPoint_basePoint : B.transportedPoint B.adm = B.W₀ := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_comapClosure (φ₁ := (B.transportedPoint B.adm : K →+* OfResidueField κ)) (φ₂ := (B.W₀ : K →+* OfResidueField κ))
    (fun f hf => by
      change B.transportedPoint B.adm f = B.W₀ f
      rw [B.transportedPoint_of_mem_comapClosure B.adm f hf, evalOnClosure_self]) z

theorem comp_transportedPoint (h : IsAdmissible v U Q c) (γ : OfResidueField κ ≃ₐ[k] OfResidueField κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) :
    (γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp (B.transportedPoint h) = B.transportedPoint (isAdmissible_comp_isometry γ hγ h) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_comapClosure (φ₁ := ((γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp (B.transportedPoint h) : K →+* OfResidueField κ))
    (φ₂ := (B.transportedPoint (isAdmissible_comp_isometry γ hγ h) : K →+* OfResidueField κ))
    (fun f hf => by
      change γ (B.transportedPoint h f) = B.transportedPoint (isAdmissible_comp_isometry γ hγ h) f
      rw [B.transportedPoint_of_mem_comapClosure h f hf, B.transportedPoint_of_mem_comapClosure _ f hf, map_evalOnClosure_of_isometry _ _ _ γ hγ]) z

section
variable {k₀ : Type*} [Field k₀] [Algebra k₀ κ] [hT : CompatibleResidueGround k₀ k κ]
  (R : Subring κ) [IsPerfectSubring R] (φ : R →+* κ)
  (hφk : ∀ a : k₀, ∃ hm : algebraMap k₀ κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k₀ κ a)

theorem transportedPoint_mem_seriesWithCoeffsIn (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAt Q c U)⁻¹ ∈ seriesWithCoeffsIn R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) (z : K) :
    B.transportedPoint h z ∈ seriesWithCoeffsIn R := by
  have hTransportedMemSeries : ∀ f ∈ B.comapClosure, B.transportedPoint h f ∈ seriesWithCoeffsIn R := fun f hf => by
    rw [B.transportedPoint_of_mem_comapClosure h f hf]; exact evalOnClosure_mem_seriesWithCoeffsIn R B.adm B.gauss h hQR hcR hUR _
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  rw [map_div₀, div_eq_mul_inv]
  refine (seriesWithCoeffsIn R).mul_mem (hTransportedMemSeries a ha) ?_
  have hWb : B.transportedPoint h b ≠ 0 := by
    rw [← norm_ne_zero_iff, B.norm_transportedPoint, ← h.norm_Q]; simpa using hb0
  obtain ⟨d, hd, hd1⟩ := hlc b hb0
  obtain ⟨e1, e2⟩ := order_eq_and_leadingCoeff_eq_of_norm_sub_lt (B.hasSameLeadingTerms_transportedPoint h b hb0)
  exact inv_mem_seriesWithCoeffsIn (hTransportedMemSeries b hb) hWb hd (by rw [e2]; exact hd1)

theorem exists_inv_leadingCoeff_transportedPoint (h : IsAdmissible v U Q c) (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1)
    (f : K) (hf : f ≠ 0) : ∃ d ∈ R, d * (B.transportedPoint h f).coeff (B.transportedPoint h f).order = 1 := by
  obtain ⟨-, e2⟩ := order_eq_and_leadingCoeff_eq_of_norm_sub_lt (B.hasSameLeadingTerms_transportedPoint h f hf)
  rw [e2]; exact hlc f hf

theorem mapCoeffsPoint_transportedPoint (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ seriesWithCoeffsIn R) (hcR : ∀ i, c i ∈ seriesWithCoeffsIn R)
    (hUR : (evalAt Q c U)⁻¹ ∈ seriesWithCoeffsIn R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) :
    mapCoeffsPoint R φ hφk (B.transportedPoint h) (B.transportedPoint_mem_seriesWithCoeffsIn R h hQR hcR hUR hlc) =
      B.transportedPoint (isAdmissible_mapCoeffsPoint R φ hφk h hQR hcR hUR) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_comapClosure (φ₁ := (mapCoeffsPoint R φ hφk (B.transportedPoint h) (B.transportedPoint_mem_seriesWithCoeffsIn R h hQR hcR hUR hlc) : K →+* OfResidueField κ))
    (φ₂ := (B.transportedPoint (isAdmissible_mapCoeffsPoint R φ hφk h hQR hcR hUR) : K →+* OfResidueField κ)) (fun f hf => by
      change mapCoeffsPoint R φ hφk (B.transportedPoint h) _ f = B.transportedPoint _ f
      rw [mapCoeffsPoint_apply, B.transportedPoint_of_mem_comapClosure (isAdmissible_mapCoeffsPoint R φ hφk h hQR hcR hUR) f hf,
        ← mapCoeffsIn_evalOnClosure R φ hφk B.adm B.gauss h hQR hcR hUR]
      congr 1
      exact Subtype.ext (B.transportedPoint_of_mem_comapClosure h f hf)) z

end

end BaseData
end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
