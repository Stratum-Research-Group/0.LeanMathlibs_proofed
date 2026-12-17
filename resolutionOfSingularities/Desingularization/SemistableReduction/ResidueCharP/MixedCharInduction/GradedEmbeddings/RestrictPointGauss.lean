import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TransformedPointUnitFactor
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointToClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.BaseParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianFunctionOfAdjoin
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

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.PointTransport
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsHenselianValue RealHahnSeriesField EvalOnClosure.BaseData hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint hiding norm_transformedPoint_sub_le isAdmissible_paramPoint exists_isHenselianFunction_transformedPoint_eq exists_transformedPoint_eq_mul_one_add isGaussPoint_restrictPoint_last
universe u
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}

theorem isGaussPoint_restrictPoint_last (B : ClosureEvaluation.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) :
    ValuationAtlases.IsGaussPoint (ValuationAtlases.restrictPoint B.P₀ v'.integer) (fun _ : Fin 1 => B.c₀ (Fin.last n)) := by
  refine ⟨fun _ => B.adm.norm_c _, fun p d => ?_⟩
  have h := B.gauss.2 (rename (fun _ : Fin 1 => Fin.last n) (map v'.integer.subtype p))
    (d.mapDomain (fun _ : Fin 1 => Fin.last n))
  rw [coeff_rename_mapDomain _ (fun a b _ => Subsingleton.elim a b), coeff_map, eval₂_rename,
    eval₂_map] at h
  exact h

theorem exists_transportedPoint_eq_mul_one_add [IsAlgClosed κ] (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1)
    (B : ClosureEvaluation.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    (hA1 : ∀ a ∈ A, v' a ≤ 1)
    (hA : ∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (α : Fin n → groundIntegers k v')
    (hα : v' (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) = 1)
    (ui : v'.integer) (hui : ui * eval (fun j => groundToIntegers (α j)) U₀ = 1) (x : K)
    (hx : x ∈ Algebra.adjoin (groundIntegers k v') (A : Set K)) (hx0 : x ≠ 0) :
    ∃ f' : (MvPolynomial (Fin 1) v'.integer →+* OfResidueField κ) → OfResidueField κ,
      ValuationAtlases.IsHenselianFunctionWithResidue (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1) f' 0 ∧
      ∀ (P : K →ₐ[k] OfResidueField κ) (s : Fin 1 → OfResidueField κ) (hP : ∀ f, ‖P f‖ = v f) (hs : ‖s 0‖ ≤ 1),
        B.transportedPoint (isAdmissible_baseParameters hv U₀ α hα hP hs) x =
          P x * (1 + f' (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint P v'.integer) s)) := by
  obtain ⟨hxV, hKS, G, ⟨a, hG⟩, hGv⟩ := exists_isHenselianFunction_of_mem_adjoin hv B hA1 hA α ui hui x hx
  let ϖ : v'.integer := ⟨x, hxV⟩
  let f : (MvPolynomial (Fin 1) v'.integer →+* OfResidueField κ) → OfResidueField κ := fun π => G π - π (C ϖ)
  have hf : ValuationAtlases.IsHenselianFunction (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1) f :=
    ⟨_, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_congr (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_add hG (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_neg (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply (C ϖ))))
      (fun π _ => sub_eq_add_neg _ _)⟩
  have := ofResidueFieldIsAlgClosed κ
  have hP₀ : ∀ r : v'.integer, ‖ValuationAtlases.restrictPoint B.P₀ v'.integer r‖₊ = v' r := fun r =>
    NNReal.eq (by rw [coe_nnnorm]; exact (B.adm.norm_Q r).trans (hv r))
  have h₁ := isAdmissible_baseParameters hv U₀ α hα B.adm.norm_Q (B.adm.norm_c (Fin.last n))
  have hθ : ‖f (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n))‖₊ ≤
      ‖B.W₀ x - B.P₀ x‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    have e : f (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n)) =
        B.transportedPoint h₁ x - B.P₀ x := by
      simp only [f]
      rw [← hGv B.P₀ _ h₁]
      simp [ValuationAtlases.evalPoint, ValuationAtlases.restrictPoint, ϖ]
    rw [e]
    exact norm_transportedPoint_sub_le B h₁ hKS
  have hθϖ : ‖B.W₀ x - B.P₀ x‖₊ < v' (ϖ : K) := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    have := B.sg x hx0
    rwa [B.adm.norm_Q, hv] at this
  obtain ⟨ρ, hρ, hν⟩ := ValuationAtlases.henselianFunctionOverconvergent_of_henselianFunction ValuationAtlases.henselianFunction_properties K v' (OfResidueField κ) 1 f hf _ _ _ ϖ hP₀
    (isGaussPoint_restrictPoint_last B) hθ hθϖ hr
  obtain ⟨S, hS, hR⟩ := hν 1 (by simpa using hρ)
  obtain ⟨f', hf'0, hf'⟩ := hR v'.integer le_rfl (fun r hr => hS r hr)
  refine ⟨f', hf'0, fun P s hP hs => ?_⟩
  have hiso : ∀ r : v'.integer, ‖ValuationAtlases.restrictPoint P v'.integer r‖₊ = v' r := fun r =>
    NNReal.eq (by rw [coe_nnnorm]; exact (hP r).trans (hv r))
  have hs' : ∀ i, ‖s i‖ ≤ 1 := fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact hs
  have e := hf' (ValuationAtlases.restrictPoint P v'.integer) s hiso hs'
  have e1 : (ValuationAtlases.restrictPoint P v'.integer).comp (Subring.inclusion (le_refl v'.integer)) =
      ValuationAtlases.restrictPoint P v'.integer := RingHom.ext fun _ => rfl
  have e2 : (fun i => ValuationAtlases.restrictPoint P v'.integer (1 : v'.integer) * s i) = s :=
    funext fun i => by rw [map_one, one_mul]
  rw [e1, e2] at e
  have e3 : f (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint P v'.integer) s) =
      B.transportedPoint (isAdmissible_baseParameters hv U₀ α hα hP hs) x - P x := by
    simp only [f]
    rw [← hGv P s (isAdmissible_baseParameters hv U₀ α hα hP hs)]
    simp [ValuationAtlases.evalPoint, ValuationAtlases.restrictPoint, ϖ]
  have e4 : ValuationAtlases.restrictPoint P v'.integer ϖ = P x := rfl
  rw [e3, e4] at e
  linear_combination e

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.PointTransport
