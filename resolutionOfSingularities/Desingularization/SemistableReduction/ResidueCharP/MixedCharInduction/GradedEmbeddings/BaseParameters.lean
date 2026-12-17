import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GroundIntegersPullback
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointToClosure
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField pointWithInverse
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint hiding isAdmissible_paramPoint paramPoint isHenselianFunction_comp_pullbackHom norm_algebraMap_groundIntegers_le_one evalPoint_comp_pullbackHom pointWithInverse_C pointWithInverse_X_none pointWithInverse_X_some restrictPoint_eval restrictPoint_groundToIntegers
universe u
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible evalAt_apply
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]
  {v' : Valuation K ℝ≥0} {n : ℕ}

noncomputable def baseParameters (α : Fin n → k) (t : OfResidueField κ) : Fin (n + 1) → OfResidueField κ :=
  Fin.snoc (α := fun _ => OfResidueField κ) (fun i => algebraMap k (OfResidueField κ) (α i)) t

theorem restrictPoint_eval (P : K →ₐ[k] OfResidueField κ) (g : Fin n → v'.integer) (p : MvPolynomial (Fin n) v'.integer) :
    ValuationAtlases.restrictPoint P v'.integer (eval g p) = eval₂ (ValuationAtlases.restrictPoint P v'.integer) (fun i => ValuationAtlases.restrictPoint P v'.integer (g i)) p := by
  change (ValuationAtlases.restrictPoint P v'.integer) (eval₂ (RingHom.id _) g p) = _
  rw [eval₂_comp_left]
  rfl

theorem restrictPoint_groundToIntegers (P : K →ₐ[k] OfResidueField κ) (a : groundIntegers k v') :
    ValuationAtlases.restrictPoint P v'.integer (groundToIntegers a) = algebraMap k (OfResidueField κ) a := by
  simp [ValuationAtlases.restrictPoint, groundToIntegers]

theorem evalPoint_comp_pullbackHom (α : Fin n → groundIntegers k v') (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval (fun j => groundToIntegers (α j)) U₀ = 1)
    (P : K →ₐ[k] OfResidueField κ) (s : Fin 1 → OfResidueField κ) :
    (ValuationAtlases.evalPoint (ValuationAtlases.restrictPoint P v'.integer) s).comp (pullbackHom α ui) =
      pointWithInverse v' (rename Fin.castSucc U₀) P (baseParameters (fun i => (α i : k)) (s 0)) := by
  have hev : eval₂ (ValuationAtlases.restrictPoint P v'.integer) (baseParameters (fun i => (α i : k)) (s 0)) (rename Fin.castSucc U₀) =
      ValuationAtlases.restrictPoint P v'.integer (eval (fun j => groundToIntegers (α j)) U₀) := by
    rw [eval₂_rename, restrictPoint_eval]
    congr 1
    funext j
    simp [baseParameters, restrictPoint_groundToIntegers]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
  · simp [pullbackHom, ValuationAtlases.evalPoint, pointWithInverse_C, ValuationAtlases.restrictPoint]
  · cases o with
    | none =>
      rw [pointWithInverse_X_none, hev]
      have e := congrArg (ValuationAtlases.restrictPoint P v'.integer) hui
      rw [map_mul, map_one] at e
      rw [← eq_inv_of_mul_eq_one_left e]
      simp [pullbackHom, pullbackVars, ValuationAtlases.evalPoint]
    | some i =>
      rw [pointWithInverse_X_some]
      induction i using Fin.lastCases with
      | last => simp [pullbackHom, pullbackVars, ValuationAtlases.evalPoint, baseParameters]
      | cast j => simp [pullbackHom, pullbackVars, ValuationAtlases.evalPoint, baseParameters, restrictPoint_groundToIntegers]

end

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ}

theorem norm_algebraMap_groundIntegers_le_one (hv : ∀ f, v f = v' f) {P : K →ₐ[k] OfResidueField κ} (hP : ∀ f, ‖P f‖ = v f) (a : groundIntegers k v') :
    ‖algebraMap k (OfResidueField κ) a‖ ≤ 1 := by
  rw [← P.commutes, hP, hv]
  exact_mod_cast a.2

theorem isAdmissible_baseParameters (hv : ∀ f, v f = v' f) (U₀ : MvPolynomial (Fin n) v'.integer) (α : Fin n → groundIntegers k v')
    (hα : v' (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) = 1)
    {P : K →ₐ[k] OfResidueField κ} (hP : ∀ f, ‖P f‖ = v f) {t : OfResidueField κ} (ht : ‖t‖ ≤ 1) :
    Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (baseParameters (fun i => (α i : k)) t) := by
  refine ⟨hP, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa [baseParameters] using ht
    | cast j => simpa [baseParameters] using norm_algebraMap_groundIntegers_le_one hv hP (α j)
  · rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply, eval₂_rename]
    have key : eval₂ (P : K →+* OfResidueField κ) (baseParameters (fun i => (α i : k)) t ∘ Fin.castSucc)
        (map v'.integer.subtype U₀) =
        P (eval (fun i => algebraMap k K (α i)) (map v'.integer.subtype U₀)) := by
      change _ = (P : K →+* OfResidueField κ) (eval₂ (RingHom.id _) _ _)
      rw [eval₂_comp_left, RingHom.comp_id]
      congr 1
      funext i
      simp [baseParameters]
    rw [key, hP, hv, hα]
    simp

theorem isHenselianFunction_comp_pullbackHom (α : Fin n → groundIntegers k v') (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval (fun j => groundToIntegers (α j)) U₀ = 1)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* OfResidueField κ) → OfResidueField κ}
    (hg : ValuationAtlases.IsHenselianFunction (denominatorIdeal v' (rename Fin.castSucc U₀)) g) :
    ValuationAtlases.IsHenselianFunction (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1) (fun π => g (π.comp (pullbackHom α ui))) := by
  obtain ⟨b, hb⟩ := hg
  have hJ : ∀ b ∈ denominatorIdeal v' (rename Fin.castSucc U₀),
      ((Ideal.Quotient.mk (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1)).comp (pullbackHom α ui)) b = 0 := by
    intro b hb
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    revert b
    change denominatorIdeal v' (rename Fin.castSucc U₀) ≤ (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1).comap (pullbackHom α ui)
    refine Ideal.span_le.2 ?_
    rintro x (⟨r, hr, rfl⟩ | rfl)
    · show pullbackHom α ui (C r) ∈ ValuationAtlases.extendedMaximalIdeal v' v'.integer 1
      rw [pullbackHom, coe_eval₂Hom, eval₂_C]
      exact Ideal.subset_span ⟨r, hr, rfl⟩
    · show pullbackHom α ui (X none * rename some (rename Fin.castSucc U₀) - 1) ∈ ValuationAtlases.extendedMaximalIdeal v' v'.integer 1
      rw [map_sub, map_mul, pullbackHom_rename, map_one]
      have hX : pullbackHom α ui (X none) = C ui := by simp [pullbackHom, pullbackVars]
      rw [hX, ← map_mul, hui, map_one, sub_self]
      exact Ideal.zero_mem _
  have hT : ∀ (b : MvPolynomial (Option (Fin (n + 1))) v'.integer) (a : MvPolynomial (Fin 1) v'.integer),
      Ideal.Quotient.mk (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1) a =
        ((Ideal.Quotient.mk (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1)).comp (pullbackHom α ui)) b →
      ValuationAtlases.IsHenselianFunctionWithResidue (ValuationAtlases.extendedMaximalIdeal v' v'.integer 1)
        (fun π : MvPolynomial (Fin 1) v'.integer →+* OfResidueField κ => (π.comp (pullbackHom α ui)) b) a :=
    fun b a ha => ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_apply (pullbackHom α ui b)) (Ideal.Quotient.eq.1 ha.symm)
  exact ⟨_, (ValuationAtlases.IsHenselianFunction.henselianFunctionComp _ (denominatorIdeal v' (rename Fin.castSucc U₀)) (fun π => π.comp (pullbackHom α ui))
    _ hT hJ).2 g b (pullbackHom α ui b) hb rfl⟩

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.PointTransport
