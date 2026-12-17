import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdmissibleSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsHenselianValue RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero pointWithInverse
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext isAdmissiblePoint_pointWithInverse coeff_one_zero isHenselianValue_add isHenselianValue_mul_denominator isHenselianValue_mul isHenselianValue_neg isHenselianValue_pointWithInverse mem_denominatorIdeal_of_norm_lt_one pointWithInverse_C pointWithInverse_X_some
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding residueFieldAdjoin paramsOfConst paramsOfConst_castSucc paramsOfConst_last
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]
  {v' : Valuation K ℝ≥0} {n : ℕ}

theorem coeff_zero_one : (1 : OfResidueField κ).coeff 0 = 1 := by
  have h := TeichmullerSeries.coeff_teichmullerHom_zero (κ := κ) 1
  rwa [map_one] at h

variable (k κ) in
structure GaussPointData (v : AbsoluteValue K ℝ) (v' : Valuation K ℝ≥0) (n : ℕ) where
  P₀ : K →ₐ[k] OfResidueField κ
  α₀ : Fin n → κ
  t₀ : κ
  hv : ∀ f, v f = v' f
  hP : ∀ f, ‖P₀ f‖ = v' f
  g₀ : IsGaussPoint P₀ (constParams α₀ t₀)

namespace GaussPointData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding IsHenselianValue RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero pointWithInverse
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding GaussPointContext isAdmissiblePoint_pointWithInverse coeff_one_zero isHenselianValue_add isHenselianValue_mul_denominator isHenselianValue_mul isHenselianValue_neg isHenselianValue_pointWithInverse mem_denominatorIdeal_of_norm_lt_one pointWithInverse_C pointWithInverse_X_some
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains.GaussPointContext hiding IsAdmissibleDenominator C_lastConstant_mem_admissibleSubring C_constants_mem_admissibleSubring admissibleSubring basePoint_integer_mem_admissibleSubring isAdmissiblePoint_gaussPointWithInverse isAdmissibleDenominator_mul isAdmissibleDenominator_one paramsOfConst_mem_admissibleSubring evalAtBasePoint exists_isHenselianValue_of_finset norm_basePoint_apply_eq_valuation isHenselianValue_mul_of_isAdmissibleDenominator evalAtBasePoint_ne_zero_of_isAdmissibleDenominator norm_le_one_of_mem_admissibleSubring gaussPointWithInverse gaussPointWithInverse_mem_admissibleSubring residue_mem_denominatorIdeal_of_norm_lt_one
variable {v : AbsoluteValue K ℝ} (G : GaussPointData k κ v v' n)

noncomputable abbrev evalAtBase (p : MvPolynomial (Fin (n + 1)) v'.integer) : OfResidueField κ :=
  eval₂ (ValuationAtlases.restrictPoint G.P₀ v'.integer) (constParams G.α₀ G.t₀) p

noncomputable abbrev gaussPoint (U₀ : MvPolynomial (Fin n) v'.integer) :
    MvPolynomial (Option (Fin (n + 1))) v'.integer →+* OfResidueField κ :=
  _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.pointWithInverse v' (rename Fin.castSucc U₀) G.P₀ (constParams G.α₀ G.t₀)

def IsAdmissibleDenominator (U₀ : MvPolynomial (Fin n) v'.integer) : Prop := ‖G.evalAtBase (rename Fin.castSucc U₀)‖ = 1

theorem norm_basePoint_eq_valuation : ∀ f, ‖G.P₀ f‖ = v f := fun f => (G.hP f).trans (G.hv f).symm

theorem isAdmissiblePoint_gaussPoint {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀) :
    ValuationAtlases.IsAdmissiblePoint (denominatorIdeal v' (rename Fin.castSucc U₀)) (G.gaussPoint U₀) :=
  _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.isAdmissiblePoint_pointWithInverse G.hP G.g₀.1 h

theorem isAdmissibleDenominator_one : G.IsAdmissibleDenominator 1 := by simp [_root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.GaussPointData.IsAdmissibleDenominator]

theorem isAdmissibleDenominator_mul {U₀ U₁ : MvPolynomial (Fin n) v'.integer} (h₀ : G.IsAdmissibleDenominator U₀) (h₁ : G.IsAdmissibleDenominator U₁) :
    G.IsAdmissibleDenominator (U₀ * U₁) := by
  unfold _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.GaussPointData.IsAdmissibleDenominator at *
  show ‖eval₂ _ _ (rename Fin.castSucc (U₀ * U₁))‖ = 1
  rw [map_mul, eval₂_mul, norm_mul]
  exact (congrArg₂ (· * ·) h₀ h₁).trans (one_mul 1)

theorem evalAtBase_ne_zero {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀) :
    G.evalAtBase (rename Fin.castSucc U₀) ≠ 0 := by
  intro e
  rw [_root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.GaussPointData.IsAdmissibleDenominator, e, norm_zero] at h
  exact zero_ne_one h

theorem isHenselianValue_mul_of_isAdmissibleDenominator {U₀ U₁ : MvPolynomial (Fin n) v'.integer} (h₁ : G.IsAdmissibleDenominator U₁) {x : OfResidueField κ}
    (hx : _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsHenselianValue v' (rename Fin.castSucc U₀) G.P₀ (constParams G.α₀ G.t₀) x) :
    _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsHenselianValue v' (rename Fin.castSucc (U₀ * U₁)) G.P₀ (constParams G.α₀ G.t₀) x := by
  rw [map_mul]
  exact isHenselianValue_mul_of_eval₂_ne_zero (G.evalAtBase_ne_zero h₁) hx

def admissibleSubring : Subring (OfResidueField κ) where
  carrier := {x | ∃ U₀, G.IsAdmissibleDenominator U₀ ∧ _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsHenselianValue v' (rename Fin.castSucc U₀) G.P₀ (constParams G.α₀ G.t₀) x}
  one_mem' := ⟨1, G.isAdmissibleDenominator_one, by
    have := _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.isHenselianValue_pointWithInverse (v' := v') (U := rename Fin.castSucc (1 : MvPolynomial (Fin n) v'.integer))
      (P₀ := G.P₀) (c₀ := constParams G.α₀ G.t₀) 1
    simpa only [map_one] using this⟩
  zero_mem' := ⟨1, G.isAdmissibleDenominator_one, by
    have := _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.isHenselianValue_pointWithInverse (v' := v') (U := rename Fin.castSucc (1 : MvPolynomial (Fin n) v'.integer))
      (P₀ := G.P₀) (c₀ := constParams G.α₀ G.t₀) 0
    simpa only [map_one, map_zero] using this⟩
  add_mem' := by
    rintro x y ⟨U₀, h₀, hx⟩ ⟨U₁, h₁, hy⟩
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.isHenselianValue_add (G.isHenselianValue_mul_of_isAdmissibleDenominator h₁ hx) ?_⟩
    rw [mul_comm]; exact G.isHenselianValue_mul_of_isAdmissibleDenominator h₀ hy
  mul_mem' := by
    rintro x y ⟨U₀, h₀, hx⟩ ⟨U₁, h₁, hy⟩
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.isHenselianValue_mul (G.isHenselianValue_mul_of_isAdmissibleDenominator h₁ hx) ?_⟩
    rw [mul_comm]; exact G.isHenselianValue_mul_of_isAdmissibleDenominator h₀ hy
  neg_mem' := by
    rintro x ⟨U₀, h₀, hx⟩
    exact ⟨U₀, h₀, _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.isHenselianValue_neg hx⟩

theorem gaussPoint_mem (U₀ : MvPolynomial (Fin n) v'.integer) (h : G.IsAdmissibleDenominator U₀) (a) : G.gaussPoint U₀ a ∈ G.admissibleSubring :=
  ⟨U₀, h, _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.isHenselianValue_pointWithInverse a⟩

theorem basePoint_mem (a : v'.integer) : G.P₀ (a : K) ∈ G.admissibleSubring := by
  have h := G.gaussPoint_mem 1 G.isAdmissibleDenominator_one (MvPolynomial.C a)
  rwa [_root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.pointWithInverse_C] at h

theorem constParams_mem (i : Fin (n + 1)) : constParams G.α₀ G.t₀ i ∈ G.admissibleSubring := by
  have h := G.gaussPoint_mem 1 G.isAdmissibleDenominator_one (X (some i))
  rwa [_root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.pointWithInverse_X_some] at h

theorem teichmullerHom_constants_mem (i : Fin n) : TeichmullerSeries.teichmullerHom (G.α₀ i) ∈ G.admissibleSubring := by
  rw [← constParams_castSucc G.α₀ G.t₀ i]
  exact G.constParams_mem _

theorem teichmullerHom_lastConstant_mem : TeichmullerSeries.teichmullerHom G.t₀ ∈ G.admissibleSubring := by
  rw [← constParams_last G.α₀ G.t₀]
  exact G.constParams_mem _

theorem norm_le_one_of_mem_admissibleSubring {x : OfResidueField κ} (hx : x ∈ G.admissibleSubring) : ‖x‖ ≤ 1 := by
  obtain ⟨U₀, h₀, g, ⟨a, hg⟩, rfl⟩ := hx
  exact (ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissiblePoint_gaussPoint h₀)).2

theorem exists_isAdmissibleDenominator_isHenselianValue (s : Finset (OfResidueField κ)) (hs : ∀ x ∈ s, x ∈ G.admissibleSubring) : ∃ U₀, G.IsAdmissibleDenominator U₀ ∧
    ∀ x ∈ s, _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsHenselianValue v' (rename Fin.castSucc U₀) G.P₀ (constParams G.α₀ G.t₀) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, G.isAdmissibleDenominator_one, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨U₀, h₀, e₀⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨U₁, h₁, e₁⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨U₀ * U₁, G.isAdmissibleDenominator_mul h₀ h₁, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm]; exact G.isHenselianValue_mul_of_isAdmissibleDenominator h₀ e₁
    · exact G.isHenselianValue_mul_of_isAdmissibleDenominator h₁ (e₀ x hx)

theorem mem_denominatorIdeal_of_norm_apply_gaussPoint_lt_one {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* OfResidueField κ) → OfResidueField κ} {a}
    (hg : ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' (rename Fin.castSucc U₀)) g a) (hs : ‖g (G.gaussPoint U₀)‖ < 1) :
    a ∈ denominatorIdeal v' (rename Fin.castSucc U₀) := by
  refine _root_.Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.mem_denominatorIdeal_of_norm_lt_one G.hP G.g₀ h ?_
  have h1 := (ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissiblePoint_gaussPoint h)).1
  have e : G.gaussPoint U₀ a = g (G.gaussPoint U₀) + -(g (G.gaussPoint U₀) - G.gaussPoint U₀ a) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hs (by rw [norm_neg]; exact h1))

end GaussPointData
end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
