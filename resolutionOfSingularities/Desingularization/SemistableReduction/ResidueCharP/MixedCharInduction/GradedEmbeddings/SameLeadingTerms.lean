import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedTrivialAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.DenominatorInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselSolutionMembership
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueBoundedSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdmissibleOnIntegers
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveChain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterWeight
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveChainOfLegalShape
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValue
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C CoeffsInBaseField hahnField_isAlgClosed hahnField_sphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding norm_eval₂_sub_lt_of_hasSameLeadingTerms exists_algEquiv_gradedTrivial_comp_eq
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]

theorem norm_sub_eval₂_lt_of_hasSameLeadingTerms {m : ℕ} {P₀ W₀ : K →ₐ[k] OfResidueField κ} {c : Fin m → OfResidueField κ} (hg : IsGaussPoint P₀ c)
    (hs : HasSameLeadingTerms P₀ W₀) {a : MvPolynomial (Fin m) K} (ha : a ≠ 0) :
    ‖eval₂ (W₀ : K →+* OfResidueField κ) c a - eval₂ (P₀ : K →+* OfResidueField κ) c a‖ <
      ‖eval₂ (P₀ : K →+* OfResidueField κ) c a‖ := by
  obtain ⟨d₀, hd₀⟩ := ne_zero_iff.1 ha
  have hpos : 0 < ‖eval₂ (P₀ : K →+* OfResidueField κ) c a‖ :=
    (norm_pos_iff.2 ((map_ne_zero _).2 hd₀)).trans_le (hg.2 a d₀)
  have e : eval₂ (W₀ : K →+* OfResidueField κ) c a - eval₂ (P₀ : K →+* OfResidueField κ) c a =
      ∑ d ∈ a.support, (W₀ (a.coeff d) - P₀ (a.coeff d)) * ∏ i, c i ^ d i := by
    rw [eval₂_eq_sum, eval₂_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [e]
  refine norm_sum_lt _ _ hpos fun d hd => ?_
  rw [norm_mul]
  have h0 : a.coeff d ≠ 0 := mem_support_iff.1 hd
  have h1 := hs (a.coeff d) h0
  have h3 : ‖∏ i, c i ^ d i‖ ≤ 1 := norm_prod_pow_le_one hg.1 d
  calc ‖W₀ (a.coeff d) - P₀ (a.coeff d)‖ * ‖∏ i, c i ^ d i‖ ≤ ‖W₀ (a.coeff d) - P₀ (a.coeff d)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) h3
    _ < ‖P₀ (a.coeff d)‖ := h1
    _ ≤ _ := hg.2 a d

theorem exists_gradedTrivial_map_eq_of_hasSameLeadingTerms [IsAlgClosed κ] {m : ℕ} {P₀ W₀ : K →ₐ[k] OfResidueField κ} (w : Fin m → κ)
    (hg : IsGaussPoint P₀ fun i => TeichmullerSeries.teichmullerHom (w i)) (hs : HasSameLeadingTerms P₀ W₀) :
    ∃ γ : OfResidueField κ ≃ₐ[k] OfResidueField κ, γ ∈ gradedTrivial k (OfResidueField κ) ∧ (∀ f, γ (P₀ f) = W₀ f) ∧
      ∀ i, γ (TeichmullerSeries.teichmullerHom (w i)) = TeichmullerSeries.teichmullerHom (w i) := by
  have : IsAlgClosed (OfResidueField κ) := ofResidueFieldIsAlgClosed κ
  set c : Fin m → OfResidueField κ := fun i => TeichmullerSeries.teichmullerHom (w i)
  let eP : MvPolynomial (Fin m) K →+* OfResidueField κ := eval₂Hom (P₀ : K →+* OfResidueField κ) c
  let eW : MvPolynomial (Fin m) K →+* OfResidueField κ := eval₂Hom (W₀ : K →+* OfResidueField κ) c
  have hcl : ∀ a, a ≠ 0 → ‖eW a - eP a‖ < ‖eP a‖ := fun a ha => norm_sub_eval₂_lt_of_hasSameLeadingTerms hg hs ha
  have hPi : Function.Injective eP := by
    rw [injective_iff_map_eq_zero]; intro a h; by_contra ha
    have := hcl a ha; rw [h, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have hWi : Function.Injective eW := by
    rw [injective_iff_map_eq_zero]; intro a h; by_contra ha
    have := hcl a ha; rw [h, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  let P₁ : FractionRing (MvPolynomial (Fin m) K) →+* OfResidueField κ := IsFractionRing.lift hPi
  let W₁ : FractionRing (MvPolynomial (Fin m) K) →+* OfResidueField κ := IsFractionRing.lift hWi
  let e : FractionRing (MvPolynomial (Fin m) K) ≃+* P₁.fieldRange :=
    RingEquiv.ofBijective P₁.rangeRestrictField P₁.rangeRestrictField_bijective
  let σ : P₁.fieldRange →+* OfResidueField κ := W₁.comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = W₁ z := fun z => congrArg W₁ (e.symm_apply_apply z)
  have hPW : ∀ z, z ≠ 0 → ‖W₁ z - P₁ z‖ < ‖P₁ z‖ := fun z hz => by
    obtain ⟨⟨a, b⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin m) K)) z
    have ha : a ≠ 0 := by rintro rfl; exact hz (IsLocalization.mk'_zero _)
    have hb : (b : MvPolynomial (Fin m) K) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    simp only [P₁, W₁, IsFractionRing.lift_mk']
    exact norm_div_sub_div_lt (hcl a ha) (hcl b hb)
  obtain ⟨ρ, h1, h2⟩ := extendsNearIdentityEmbedding (OfResidueField κ) (ofResidueFieldSphericallyComplete κ) _ σ fun x hx => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ]
    have hz : z ≠ 0 := by rintro rfl; exact hx (map_zero e)
    exact hPW z hz
  have h3 : ∀ z, ρ (P₁ z) = W₁ z := fun z => (h2 (e z)).trans (hσ z)
  have hC : ∀ f : K, P₁ (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
      (MvPolynomial.C f)) = P₀ f ∧ W₁ (algebraMap (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)) (MvPolynomial.C f)) = W₀ f := fun f => by
    refine ⟨?_, ?_⟩ <;> simp [P₁, W₁, eP, eW, IsFractionRing.lift_algebraMap]
  have hX : ∀ i, P₁ (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
      (X i)) = c i ∧ W₁ (algebraMap (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)) (X i)) = c i := fun i => by
    refine ⟨?_, ?_⟩ <;> simp [P₁, W₁, eP, eW, IsFractionRing.lift_algebraMap]
  have hk : ∀ f, ρ (P₀ f) = W₀ f := fun f => by rw [← (hC f).1, h3, (hC f).2]
  let ρ' : OfResidueField κ ≃ₐ[k] OfResidueField κ := AlgEquiv.ofRingEquiv (f := ρ) fun a => by
    have := hk (algebraMap k K a); rwa [P₀.commutes, W₀.commutes] at this
  exact ⟨ρ', h1, hk, fun i => by
    show ρ (c i) = c i
    have := h3 (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) (X i))
    rwa [(hX i).1, (hX i).2] at this⟩

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
