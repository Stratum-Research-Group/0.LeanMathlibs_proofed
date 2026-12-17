import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IntegralClosureMaps
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.coeff_zero RealHahnSeriesField.norm_C_le_one CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding residueFieldAdjoin coeff_zero_evalAt_rename_castSucc coeff_zero_evalAt_rename_eq_aeval_of_lift paramsOfConst paramsOfConst_castSucc paramsOfConst_last evalAt evalAt_C evalAt_X evalAt_apply evalAt_mem_rangeClosure exists_mvPolynomial_lift exists_mul_coeff_zero_evalAt_eq awayLift norm_paramsOfConst_le_one norm_evalAt_rename_castSucc_le_one norm_eq_one_of_le_one_of_coeff_zero_ne_zero
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_eq_zero_iff coeff_zero_eval₂
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
section
variable {k₀ : Type*} [Field k₀] {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {n : ℕ}

noncomputable def constParams (α₀ : Fin n → κ) (t₀ : κ) : Fin (n + 1) → OfResidueField κ :=
  Fin.snoc (fun i => TeichmullerSeries.teichmullerHom (α₀ i)) (TeichmullerSeries.teichmullerHom t₀)

theorem constParams_castSucc (α₀ : Fin n → κ) (t₀ : κ) (i : Fin n) :
    constParams α₀ t₀ (Fin.castSucc i) = TeichmullerSeries.teichmullerHom (α₀ i) := Fin.snoc_castSucc (α := fun _ => OfResidueField κ) _ _ _

theorem constParams_last (α₀ : Fin n → κ) (t₀ : κ) : constParams α₀ t₀ (Fin.last n) = TeichmullerSeries.teichmullerHom t₀ :=
  Fin.snoc_last (α := fun _ => OfResidueField κ) _ _

theorem norm_constParams_le_one (α₀ : Fin n → κ) (t₀ : κ) (i : Fin (n + 1)) : ‖constParams α₀ t₀ i‖ ≤ 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [constParams_last]; exact TeichmullerSeries.norm_teichmullerHom_le_one _
  · rw [constParams_castSucc]; exact TeichmullerSeries.norm_teichmullerHom_le_one _

variable (P₀ : K →ₐ[k] OfResidueField κ) (α₀ : Fin n → κ) (t₀ : κ)

variable {P₀ α₀ t₀}

theorem coeff_zero_evalAt_rename_castSucc (hP : ∀ f, ‖P₀ f‖ = v f) {p : MvPolynomial (Fin n) K}
    (hp : ∀ m, v (p.coeff m) ≤ 1) :
    (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)).coeff 0 =
      ∑ m ∈ p.support, (P₀ (p.coeff m)).coeff 0 * ∏ i, α₀ i ^ m i := by
  rw [evalAt_apply, eval₂_rename]
  have e : (constParams α₀ t₀ ∘ Fin.castSucc) = fun i => TeichmullerSeries.teichmullerHom (α₀ i) := funext (constParams_castSucc α₀ t₀)
  rw [e, coeff_zero_eval₂_of_norm_le_one (fun i => TeichmullerSeries.norm_teichmullerHom_le_one _) (fun m => (hP _).trans_le (hp m))]
  simp only [TeichmullerSeries.coeff_teichmullerHom_zero]

theorem norm_evalAt_rename_castSucc_le_one (hP : ∀ f, ‖P₀ f‖ = v f) {p : MvPolynomial (Fin n) K}
    (hp : ∀ m, v (p.coeff m) ≤ 1) : ‖evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)‖ ≤ 1 := by
  rw [evalAt_apply, eval₂_rename]
  exact norm_eval₂_le (fun i => norm_constParams_le_one α₀ t₀ _) zero_le_one fun m => (hP _).trans_le (hp m)

theorem exists_mvPolynomial_lift (r : MvPolynomial (Fin n) (hT.residueFieldOfPoint P₀)) :
    ∃ p : MvPolynomial (Fin n) K, (∀ m, ‖P₀ (p.coeff m)‖ ≤ 1) ∧
      ∀ m, (P₀ (p.coeff m)).coeff 0 = r.coeff m := by
  classical
  have hch : ∀ c : hT.residueFieldOfPoint P₀, ∃ f, ‖P₀ f‖ ≤ 1 ∧ (c : κ) = (P₀ f).coeff 0 :=
    fun c => hT.mem_residueFieldOfPoint_iff.1 c.2
  choose F hF1 hF2 using hch
  let F' : hT.residueFieldOfPoint P₀ → K := fun c => if c = 0 then 0 else F c
  have hF'0 : F' 0 = 0 := by simp [F']
  let p : MvPolynomial (Fin n) K := ∑ m ∈ r.support, monomial m (F' (r.coeff m))
  have hp : ∀ m, p.coeff m = F' (r.coeff m) := fun m => by
    simp only [p, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, hF'0]
  refine ⟨p, fun m => ?_, fun m => ?_⟩
  · rw [hp]
    by_cases h : r.coeff m = 0
    · simp [F', h]
    · simp only [F', if_neg h]; exact hF1 _
  · rw [hp]
    by_cases h : r.coeff m = 0
    · simp [F', h]
    · simp only [F', if_neg h]; exact (hF2 _).symm

theorem coeff_zero_evalAt_rename_eq_aeval (hP : ∀ f, ‖P₀ f‖ = v f) {p : MvPolynomial (Fin n) K} {r : MvPolynomial (Fin n) (hT.residueFieldOfPoint P₀)}
    (hp1 : ∀ m, ‖P₀ (p.coeff m)‖ ≤ 1) (hp2 : ∀ m, (P₀ (p.coeff m)).coeff 0 = r.coeff m) :
    (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)).coeff 0 = aeval α₀ r := by
  classical
  rw [coeff_zero_evalAt_rename_castSucc hP (fun m => (hP _).symm.trans_le (hp1 m)), aeval_eq_eval₂Hom, coe_eval₂Hom,
    eval₂_eq']
  have h1 : ∑ m ∈ p.support, (P₀ (coeff m p)).coeff 0 * ∏ i, α₀ i ^ m i =
      ∑ m ∈ p.support ∪ r.support, (P₀ (coeff m p)).coeff 0 * ∏ i, α₀ i ^ m i :=
    Finset.sum_subset Finset.subset_union_left (fun m _ hm => by
      rw [notMem_support_iff.1 hm, map_zero, TeichmullerSeries.coeff_zero, zero_mul])
  have h2 : ∑ m ∈ r.support, (algebraMap (hT.residueFieldOfPoint P₀) κ) (coeff m r) * ∏ i, α₀ i ^ m i =
      ∑ m ∈ p.support ∪ r.support, (algebraMap (hT.residueFieldOfPoint P₀) κ) (coeff m r) * ∏ i, α₀ i ^ m i :=
    Finset.sum_subset Finset.subset_union_right (fun m _ hm => by
      rw [notMem_support_iff.1 hm, map_zero, zero_mul])
  rw [h1, h2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hp2]; rfl

theorem exists_coeff_zero_mul_eq_of_mem_sup_adjoin (hP : ∀ f, ‖P₀ f‖ = v f) {z : κ}
    (hz : z ∈ (hT.residueFieldOfPoint P₀ ⊔ IntermediateField.adjoin k₀ (range α₀) : IntermediateField k₀ κ))
    (hz0 : z ≠ 0) : ∃ p q : MvPolynomial (Fin n) K,
      ‖evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)‖ ≤ 1 ∧
      ‖evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc q)‖ ≤ 1 ∧
      (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)).coeff 0 ≠ 0 ∧
      z * (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc q)).coeff 0 =
        (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)).coeff 0 := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.mem_restrictScalars,
    IntermediateField.mem_adjoin_range_iff] at hz
  obtain ⟨r, s, hrs⟩ := hz
  obtain ⟨p, hp1, hp2⟩ := exists_mvPolynomial_lift (P₀ := P₀) r
  obtain ⟨q, hq1, hq2⟩ := exists_mvPolynomial_lift (P₀ := P₀) s
  have hs0 : aeval α₀ s ≠ 0 := by
    intro h0; rw [h0, div_zero] at hrs; exact hz0 hrs
  refine ⟨p, q, norm_evalAt_rename_castSucc_le_one hP fun m => (hP _).symm.trans_le (hp1 m),
    norm_evalAt_rename_castSucc_le_one hP fun m => (hP _).symm.trans_le (hq1 m), ?_, ?_⟩
  · rw [coeff_zero_evalAt_rename_eq_aeval hP hp1 hp2]
    intro h0; rw [h0, zero_div] at hrs; exact hz0 hrs
  · rw [coeff_zero_evalAt_rename_eq_aeval hP hp1 hp2, coeff_zero_evalAt_rename_eq_aeval hP hq1 hq2, hrs, div_mul_cancel₀ _ hs0]

noncomputable abbrev residueBound (P₀ : K →ₐ[k] OfResidueField κ) (α₀ : Fin n → κ) : IntermediateField k₀ κ :=
  hT.residueFieldOfPoint P₀ ⊔ IntermediateField.adjoin k₀ (range α₀)

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
