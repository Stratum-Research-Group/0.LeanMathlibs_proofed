import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TransformedPointApproximation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointToClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.BaseParameters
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsHenselianValue RealHahnSeriesField EvalOnClosure.BaseData
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint hiding norm_transformedPoint_sub_le paramPoint exists_isHenselianFunction_transformedPoint_eq isHenselianFunction_comp_pullbackHom evalOnClosure_apply_eq apply_pointWithInverse_mem_rangeClosure evalPoint_comp_pullbackHom restrictPoint_groundToIntegers
universe u
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible evalOnClosure_point norm_evalOnClosure_le
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}

theorem exists_isHenselianFunction_of_mem_adjoin (hv : ∀ f, v f = v' f)
    (B : ClosureEvaluation.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    (hA1 : ∀ a ∈ A, v' a ≤ 1)
    (hA : ∀ f ∈ A, IsHenselianValue v' (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (α : Fin n → groundIntegers k v') (ui : v'.integer)
    (hui : ui * eval (fun j => groundToIntegers (α j)) U₀ = 1) (x : K)
    (hx : x ∈ Algebra.adjoin (groundIntegers k v') (A : Set K)) :
    v' x ≤ 1 ∧ x ∈ B.comapClosure ∧ ∃ G : (MvPolynomial (Fin 1) v'.integer →+* OfResidueField κ) → OfResidueField κ,
      ValuationAtlases.IsHenselianFunction (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1) G ∧ ∀ (P : K →ₐ[k] OfResidueField κ) (s : Fin 1 → OfResidueField κ)
        (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (baseParameters (fun i => (α i : k)) (s 0))),
        B.transportedPoint h x = G (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint P v'.integer) s) := by
  have hU := rename_castSucc_map_subtype U₀
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨g, hg, hW⟩ := hA a ha
    have hT := apply_pointWithInverse_mem_rangeClosure hv hU B.adm B.gauss hg
    have hMemComapClosure : a ∈ B.comapClosure := by
      change B.W₀ a ∈ B.closure; rw [hW]; exact hT
    refine ⟨hA1 a ha, hMemComapClosure, _, isHenselianFunction_comp_pullbackHom α ui U₀ hui hg, fun P s h => ?_⟩
    rw [B.transportedPoint_of_mem_comapClosure h a hMemComapClosure]
    have e : (⟨B.W₀ a, hMemComapClosure⟩ : B.closure) = ⟨_, hT⟩ := Subtype.ext hW
    rw [e, evalOnClosure_apply_of_isHenselianFunction hv hU B.adm B.gauss hg hT h, evalPoint_comp_pullbackHom α ui U₀ hui P s]
  | algebraMap r =>
    refine ⟨r.2, B.algebraMap_mem_comapClosure r, fun π => π (C (groundToIntegers r)), ⟨_, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩,
      fun P s h => ?_⟩
    change B.transportedPoint h (algebraMap k K r) = _
    rw [AlgHom.commutes]
    simp [ValuationAtlases.evalPoint, restrictPoint_groundToIntegers]
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hxK, G, ⟨a, hG⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, G', ⟨b, hG'⟩, hyG⟩ := hy
    refine ⟨(v'.integer.add_mem hx1 hy1 :), add_mem hxK hyK, _,
      ⟨_, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_add hG hG'⟩, fun P s h => ?_⟩
    rw [map_add, hxG P s h, hyG P s h]
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hxK, G, ⟨a, hG⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, G', ⟨b, hG'⟩, hyG⟩ := hy
    refine ⟨(v'.integer.mul_mem hx1 hy1 :), mul_mem hxK hyK, _,
      ⟨_, ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_mul hG hG'⟩, fun P s h => ?_⟩
    rw [map_mul, hxG P s h, hyG P s h]

theorem norm_transportedPoint_sub_le (B : ClosureEvaluation.BaseData k κ v (rename Fin.castSucc (map v'.integer.subtype U₀)))
    {Q : K →ₐ[k] OfResidueField κ} {c : Fin (n + 1) → OfResidueField κ}
    (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) Q c) {x : K} (hx : x ∈ B.comapClosure) :
    ‖B.transportedPoint h x - Q x‖ ≤ ‖B.W₀ x - B.P₀ x‖ := by
  rw [B.transportedPoint_of_mem_comapClosure h x hx, ← evalOnClosure_apply_point B.adm B.gauss h x, ← map_sub]
  exact Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.norm_evalOnClosure_le B.adm B.gauss h _

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.PointTransport
