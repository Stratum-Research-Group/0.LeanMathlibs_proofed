import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.PointWithInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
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
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.PointTransport
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField pointWithInverse
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ParamPoint hiding evalOnClosure_comp_basePointHom eval₂_restrictPoint_eq_evalAt evalOnClosure_apply_eq exists_mem_rangeClosure_evalOnClosure_eq apply_pointWithInverse_mem_rangeClosure pointWithInverse_C isAdmissiblePoint_pointWithInverse pointWithInverse_mem_rangeClosure pointWithInverse_X_none pointWithInverse_rename_some pointWithInverse_X_some basePointHom
universe u

section
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible evalOnClosure evalOnClosure_point evalOnClosure_param evalOnClosure_awayLift evalAt evalAt_apply evalAt_mem_rangeClosure mapCoeff awayLift awayLift_algebraMap point_apply_mem_rangeClosure param_mem_rangeClosure mem_rangeClosure_of_mul_pow_eq norm_evalOnClosure_le
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open scoped NNReal
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {N : ℕ} {U₁ : MvPolynomial (Fin N) v'.integer}
  {U : MvPolynomial (Fin N) K}

theorem eval₂_restrictPoint_eq_evalAt (hU : U = map v'.integer.subtype U₁) (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) :
    eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c U₁ = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt Q c U := by
  subst hU; rw [Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_apply, eval₂_map]; rfl

theorem pointWithInverse_X_none (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) :
    pointWithInverse v' U₁ Q c (X none) = (eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c U₁)⁻¹ := by simp [pointWithInverse]

theorem pointWithInverse_X_some (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) (i : Fin N) :
    pointWithInverse v' U₁ Q c (X (some i)) = c i := by simp [pointWithInverse]

theorem pointWithInverse_C (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) (r : v'.integer) :
    pointWithInverse v' U₁ Q c (C r) = Q r := by simp [pointWithInverse, ValuationAtlases.restrictPoint]

theorem pointWithInverse_rename_some (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) :
    pointWithInverse v' U₁ Q c (rename some U₁) = eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c U₁ := by
  simp only [pointWithInverse, coe_eval₂Hom, eval₂_rename]; rfl

theorem isAdmissiblePoint_pointWithInverse (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    {Q : K →ₐ[k] OfResidueField κ} {c : Fin N → OfResidueField κ} (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U Q c) :
    ValuationAtlases.IsAdmissiblePoint (denominatorIdeal v' U₁) (pointWithInverse v' U₁ Q c) := by
  have hE : eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c U₁ = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt Q c U := eval₂_restrictPoint_eq_evalAt hU Q c
  have hb : ∀ a, ‖pointWithInverse v' U₁ Q c a‖ ≤ 1 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [pointWithInverse_C, h.norm_Q, hv]; exact r.2
    | add p q hp hq =>
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
    | mul_X p o hp =>
      rw [map_mul, norm_mul]
      refine mul_le_one₀ hp (norm_nonneg _) ?_
      cases o with
      | none => rw [pointWithInverse_X_none, hE, norm_inv, h.norm_U, inv_one]
      | some i => rw [pointWithInverse_X_some]; exact h.norm_c i
  refine ⟨hb, fun a ha => ?_⟩
  let J : Ideal (MvPolynomial (Option (Fin N)) v'.integer) :=
    { carrier := {a | ‖pointWithInverse v' U₁ Q c a‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c' x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, norm_mul] at *
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hb c')) hx }
  have hJ : denominatorIdeal v' U₁ ≤ J := by
    refine Ideal.span_le.2 ?_
    rintro x (⟨r, hr, rfl⟩ | rfl)
    · show ‖pointWithInverse v' U₁ Q c (C r)‖ < 1
      rw [pointWithInverse_C, h.norm_Q, hv]; exact hr
    · show ‖pointWithInverse v' U₁ Q c (X none * rename some U₁ - 1)‖ < 1
      have h0 : eval₂ (ValuationAtlases.restrictPoint Q v'.integer) c U₁ ≠ 0 := by rw [hE]; exact h.evalAt_ne_zero
      rw [map_sub, map_mul, pointWithInverse_X_none, pointWithInverse_rename_some, inv_mul_cancel₀ h0, map_one, sub_self,
        norm_zero]
      exact one_pos
  exact hJ ha

variable {P₀ Q : K →ₐ[k] OfResidueField κ} {c₀ c : Fin N → OfResidueField κ}

theorem pointWithInverse_mem_rangeClosure (hU : U = map v'.integer.subtype U₁) (h₀ : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U P₀ c₀) (a) :
    pointWithInverse v' U₁ P₀ c₀ a ∈ rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero) := by
  induction a using MvPolynomial.induction_on with
  | C r => rw [pointWithInverse_C]; exact apply_mem_rangeClosure_localizationLift h₀ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]; refine mul_mem hp ?_
    cases o with
    | none =>
      rw [pointWithInverse_X_none, eval₂_restrictPoint_eq_evalAt hU]
      exact mem_rangeClosure_of_mul_pow_eq_evalAt P₀ c₀ h₀.evalAt_ne_zero 1 1 (by rw [pow_one, inv_mul_cancel₀ h₀.evalAt_ne_zero, map_one])
    | some i => rw [pointWithInverse_X_some]; exact param_mem_rangeClosure_localizationLift h₀ i

noncomputable def gaussPointToClosure (hU : U = map v'.integer.subtype U₁) (h₀ : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U P₀ c₀) :
    MvPolynomial (Option (Fin N)) v'.integer →+* rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero) :=
  (pointWithInverse v' U₁ P₀ c₀).codRestrict _ (pointWithInverse_mem_rangeClosure hU h₀)

theorem evalOnClosure_comp_gaussPointToClosure (hU : U = map v'.integer.subtype U₁) (h₀ : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U P₀ c₀) (g₀ : IsGaussPoint P₀ c₀)
    (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U Q c) : (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure h₀ g₀ h).comp (gaussPointToClosure hU h₀) = pointWithInverse v' U₁ Q c := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
  · have e : gaussPointToClosure hU h₀ (C r) = ⟨P₀ r, apply_mem_rangeClosure_localizationLift h₀ r⟩ := Subtype.ext (pointWithInverse_C P₀ c₀ r)
    rw [RingHom.comp_apply, e, evalOnClosure_apply_point, pointWithInverse_C]
  · cases o with
    | some i =>
      have e : gaussPointToClosure hU h₀ (X (some i)) = ⟨c₀ i, param_mem_rangeClosure_localizationLift h₀ i⟩ := Subtype.ext (pointWithInverse_X_some P₀ c₀ i)
      rw [RingHom.comp_apply, e, evalOnClosure_apply_params, pointWithInverse_X_some]
    | none =>
      set x : rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero) := ⟨Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt P₀ c₀ U, Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt_mem_rangeClosure P₀ c₀ h₀.evalAt_ne_zero U⟩
      have hx : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure h₀ g₀ h x = Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt Q c U := by
        have := evalOnClosure_localizationLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) U)
        simp only [localizationLift_algebraMap] at this
        exact this
      have e1 : gaussPointToClosure hU h₀ (X none) * x = 1 := Subtype.ext (by
        change pointWithInverse v' U₁ P₀ c₀ (X none) * Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt P₀ c₀ U = 1
        rw [pointWithInverse_X_none, eval₂_restrictPoint_eq_evalAt hU, inv_mul_cancel₀ h₀.evalAt_ne_zero])
      have e2 := congrArg (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure h₀ g₀ h) e1
      rw [map_mul, map_one, hx] at e2
      rw [RingHom.comp_apply, eq_inv_of_mul_eq_one_left e2, pointWithInverse_X_none, eval₂_restrictPoint_eq_evalAt hU]

theorem exists_evalOnClosure_eq_of_isHenselianFunction (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U P₀ c₀) (g₀ : IsGaussPoint P₀ c₀) {g} (hg : ValuationAtlases.IsHenselianFunction (denominatorIdeal v' U₁) g) :
    ∃ x : rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero), (x : OfResidueField κ) = g (pointWithInverse v' U₁ P₀ c₀) ∧
      ∀ (Q : K →ₐ[k] OfResidueField κ) (c : Fin N → OfResidueField κ) (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U Q c),
        Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure h₀ g₀ h x = g (pointWithInverse v' U₁ Q c) := by
  obtain ⟨a₀, p, z, -, hz⟩ := hg
  have hπ₀ := isAdmissiblePoint_pointWithInverse hv hU h₀
  obtain ⟨y, hy, -⟩ := ValuationAtlases.IsHenselianFunction.existsUnique_isHenselSolution p (pointWithInverse v' U₁ P₀ c₀) hπ₀
  have hyT := mem_of_isHenselSolution p _ hπ₀ _ (isClosed_rangeClosure _) (pointWithInverse_mem_rangeClosure hU h₀) y hy
  let y' : Fin p.m → rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero) := fun i => ⟨y i, hyT i⟩
  have hsub : (rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero)).subtype.comp (gaussPointToClosure hU h₀) = pointWithInverse v' U₁ P₀ c₀ :=
    RingHom.ext fun _ => rfl
  have key : ∀ w, eval₂ (pointWithInverse v' U₁ P₀ c₀) y w = ((eval₂ (gaussPointToClosure hU h₀) y' w : rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero)) : OfResidueField κ) := fun w => by
    have := eval₂_comp_left (rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero)).subtype (gaussPointToClosure hU h₀) y' w
    rw [hsub] at this
    exact this.symm
  refine ⟨eval₂ (gaussPointToClosure hU h₀) y' z, by rw [hz _ hπ₀ y hy, key], fun Q c h => ?_⟩
  set E := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure h₀ g₀ h
  have hE := evalOnClosure_comp_gaussPointToClosure hU h₀ g₀ h
  have keyE : ∀ w, E (eval₂ (gaussPointToClosure hU h₀) y' w) = eval₂ (pointWithInverse v' U₁ Q c) (fun i => E (y' i)) w :=
    fun w => by rw [eval₂_comp_left, hE]; rfl
  have hsol : p.IsHenselSolution (pointWithInverse v' U₁ Q c) (fun i => E (y' i)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← keyE]
      have : eval₂ (gaussPointToClosure hU h₀) y' (p.G i) = 0 := Subtype.ext (by rw [← key]; exact hy.1 i)
      rw [this, map_zero]
    · have e : pointWithInverse v' U₁ Q c (p.y₀ i) = E (gaussPointToClosure hU h₀ (p.y₀ i)) := by
        rw [← hE]; rfl
      rw [e, ← map_sub]
      exact lt_of_le_of_lt (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.norm_evalOnClosure_le h₀ g₀ h _) (hy.2 i)
  rw [hz _ (isAdmissiblePoint_pointWithInverse hv hU h) _ hsol, keyE]

theorem apply_pointWithInverse_mem_rangeClosure (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U P₀ c₀) (g₀ : IsGaussPoint P₀ c₀) {g} (hg : ValuationAtlases.IsHenselianFunction (denominatorIdeal v' U₁) g) :
    g (pointWithInverse v' U₁ P₀ c₀) ∈ rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero) := by
  obtain ⟨x, hx, -⟩ := exists_evalOnClosure_eq_of_isHenselianFunction hv hU h₀ g₀ hg
  rw [← hx]; exact x.2

theorem evalOnClosure_apply_of_isHenselianFunction (hv : ∀ f, v f = v' f) (hU : U = map v'.integer.subtype U₁)
    (h₀ : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U P₀ c₀) (g₀ : IsGaussPoint P₀ c₀) {g} (hg : ValuationAtlases.IsHenselianFunction (denominatorIdeal v' U₁) g)
    (hx : g (pointWithInverse v' U₁ P₀ c₀) ∈ rangeClosure (localizationLift U P₀ c₀ h₀.evalAt_ne_zero)) (h : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v U Q c) :
    Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalOnClosure h₀ g₀ h ⟨_, hx⟩ = g (pointWithInverse v' U₁ Q c) := by
  obtain ⟨x, hx', hE⟩ := exists_evalOnClosure_eq_of_isHenselianFunction hv hU h₀ g₀ hg
  have : x = ⟨_, hx⟩ := Subtype.ext hx'
  rw [← this, hE]

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.PointTransport
