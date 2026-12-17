import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.WordPointCoefficientMap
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ClassWord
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
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.norm_of_ne_zero IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible BaseData C_mem_coeffSubring coeffSubring mapCoeffSubring_C mapCoeffSubring_eq_self WordBaseData paramsOfConst paramsOfConst_castSucc paramsOfConst_last evalAt evalAt_mem_coeffSubring inv_mem_coeffSubring mem_coeffSubring norm_mapCoeffSubring_le order_eq_zero_of_norm_eq_one mapCoeffComp mapCoeffComp_apply
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
theorem order_eq_zero_of_norm_eq_one {κ : Type*} [Field κ] [TeichmullerSeries.Parameters κ] {x : OfResidueField κ} (h : ‖x‖ = 1) : x.order = 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  rw [TeichmullerSeries.norm_eq_exp_neg_order hx] at h
  have := Real.exp_eq_one_iff _ |>.1 h
  linarith

section
variable {k₀ : Type*} [Field k₀] {k K κ I : Type*} [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) v N}
  {S : MoveSystem k₀ κ (isometries k (OfResidueField κ)) (PointClass k κ v) (GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsMoveSystemOfFamilies T S) (St : WordSetup S R sh) {ι : Type}

namespace BaseData
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.norm_of_ne_zero IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible BaseData C_mem_coeffSubring coeffSubring mapCoeffSubring_C mapCoeffSubring_eq_self WordBaseData paramsOfConst paramsOfConst_castSucc paramsOfConst_last evalAt evalAt_mem_coeffSubring inv_mem_coeffSubring mem_coeffSubring norm_mapCoeffSubring_le order_eq_zero_of_norm_eq_one mapCoeffComp mapCoeffComp_apply
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure.BaseData hiding admissibleSubring transformedPoint_congr
theorem transportedPoint_congr {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k₀ κ] [Algebra k (OfResidueField κ)] [hT : CompatibleResidueGround k₀ k κ]
    {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K} (B : BaseData k κ v U)
    {Q Q' : K →ₐ[k] OfResidueField κ} {c c' : Fin N → OfResidueField κ} (eQ : Q = Q') (ec : c = c') (h : IsAdmissible v U Q c)
    (h' : IsAdmissible v U Q' c') : B.transportedPoint h = B.transportedPoint h' := by subst eQ ec; rfl

end BaseData
namespace WordSetup
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.norm_of_ne_zero IsAttachedSystem CoeffsInBaseField GradedEmbedding PointClass pointsOverValuation pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible BaseData C_mem_coeffSubring coeffSubring mapCoeffSubring_C mapCoeffSubring_eq_self WordBaseData paramsOfConst paramsOfConst_castSucc paramsOfConst_last evalAt evalAt_mem_coeffSubring inv_mem_coeffSubring mem_coeffSubring norm_mapCoeffSubring_le order_eq_zero_of_norm_eq_one mapCoeffComp mapCoeffComp_apply
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure.WordBaseData hiding denominator wordPoint_cons mapCoeffComp_wordPoint isNear_mapCoeffComp
variable (Rs : Subring κ) [IsPerfectSubring Rs] (φ : Rs →+* κ)
  (hφk : ∀ a : k₀, ∃ hm : algebraMap k₀ κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k₀ κ a)

include hc in
theorem mapCoeffsPoint_pointWord {y : PointClass k κ v} {P : K →ₐ[k] OfResidueField κ} (hP : P ∈ pointsOver k κ v) (hy : toPointClass P hP = y)
    (hPR : ∀ f γ, (P f).coeff γ ∈ Rs)
    (hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ)
    (hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1)
    (x x' : ι → κ) (hxR : ∀ i, x i ∈ Rs) (hxφ : ∀ i, φ ⟨x i, hxR i⟩ = x' i) :
    ∀ (Λ : List (LetterParams ι (M * N))),
    (∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval (x ∘ l.1) (St.reducedDenominator hc y) = 1) →
    (∀ l ∈ Λ, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0) →
    ∃ hm : ∀ f, St.pointWord Λ x P f ∈ seriesWithCoeffsIn Rs,
      (∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (St.pointWord Λ x P f).coeff (St.pointWord Λ x P f).order = 1) ∧
      mapCoeffsPoint Rs φ hφk (St.pointWord Λ x P) hm = St.pointWord Λ x' P := by
  have hRaeval : ∀ q : MvPolynomial ι ℤ, aeval x q ∈ Rs ∧
      ∀ h : aeval x q ∈ Rs, φ ⟨_, h⟩ = aeval x' q := fun q => by
    let xs : ι → Rs := fun i => ⟨x i, hxR i⟩
    have e1 : (Rs.subtype) (aeval xs q) = aeval x q :=
      (MvPolynomial.comp_aeval_apply (f := xs) (Rs.subtype.toIntAlgHom) q).trans (by rfl)
    have e2 : φ (aeval xs q) = aeval x' q := by
      have := MvPolynomial.comp_aeval_apply (f := xs) (φ.toIntAlgHom) q
      refine this.trans ?_
      have e3 : (fun i => φ.toIntAlgHom (xs i)) = x' := funext fun i => hxφ i
      rw [e3]
    refine ⟨e1 ▸ (aeval xs q).2, fun h => ?_⟩
    rw [← e2]; congr 1; exact Subtype.ext e1.symm
  intro Λ
  induction Λ with
  | nil =>
    intro _ _
    have hm : ∀ f, St.pointWord [] x P f ∈ seriesWithCoeffsIn Rs := fun f => mem_seriesWithCoeffsIn.2 (hPR f)
    refine ⟨hm, hPlc, AlgHom.ext fun f => ?_⟩
    rw [mapCoeffsPoint_apply]
    exact mapCoeffsIn_eq_self Rs φ _ fun γ => hPφ f γ _
  | cons l Λ ih =>
    intro hu hu'
    obtain ⟨hm, hlc, hφQ⟩ := ih (fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hu' l' (List.mem_cons_of_mem _ hl'))
    set Q := St.pointWord Λ x P
    set c := constParams (x ∘ l.1) (aeval x l.2)
    have hQ := St.pointWord_mem_pointsOver Λ x hP
    have hxi : S.xi (toPointClass Q hQ) = S.xi y := by rw [St.grade_toPointClass_pointWord hc Λ x hP, hy]
    obtain ⟨e, he, he1⟩ := hu l List.mem_cons_self
    have hu0 : aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0 := fun h0 => by rw [h0, mul_zero] at he1; exact zero_ne_one he1
    have ha : IsAdmissible v St.denominator Q c := St.isAdmissible_constParams hc hQ hxi _ hu0
    have hcR : ∀ i, c i ∈ seriesWithCoeffsIn Rs := fun i => by
      induction i using Fin.lastCases with
      | last =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.last _) ∈ seriesWithCoeffsIn Rs
        rw [constParams_last]; exact teichmullerHom_mem_seriesWithCoeffsIn (hRaeval l.2).1
      | cast i =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.castSucc i) ∈ seriesWithCoeffsIn Rs
        rw [constParams_castSucc]; exact teichmullerHom_mem_seriesWithCoeffsIn (hxR _)
    have hUR : (evalAt Q c St.denominator)⁻¹ ∈ seriesWithCoeffsIn Rs := by
      refine inv_mem_seriesWithCoeffsIn (evalAt_mem_seriesWithCoeffsIn Rs hm hcR _) ha.evalAt_ne_zero he ?_
      rw [order_eq_zero_of_norm_eq_one ha.norm_U, ← St.aeval_reducedDenominator_eq_coeff_zero hc y hQ hxi _ _]
      exact he1
    have hW := St.pointStep_of_isAdmissible ha
    have hmem : ∀ f, St.pointWord (l :: Λ) x P f ∈ seriesWithCoeffsIn Rs := fun f => by
      rw [pointWord_cons, hW]; exact St.B.transportedPoint_mem_seriesWithCoeffsIn Rs ha hm hcR hUR hlc f
    refine ⟨hmem, fun f hf => ?_, ?_⟩
    · rw [pointWord_cons, hW]; exact St.B.exists_inv_leadingCoeff_transportedPoint Rs ha hlc f hf
    · have hQ' := St.pointWord_mem_pointsOver Λ x' hP
      have hxi' : S.xi (toPointClass _ hQ') = S.xi y := by rw [St.grade_toPointClass_pointWord hc Λ x' hP, hy]
      have ha' : IsAdmissible v St.denominator (St.pointWord Λ x' P) (constParams (x' ∘ l.1) (aeval x' l.2)) :=
        St.isAdmissible_constParams hc hQ' hxi' _ (hu' l List.mem_cons_self)
      have e1 := St.B.mapCoeffsPoint_transportedPoint Rs φ hφk ha hm hcR hUR hlc
      have e2 : mapCoeffsPoint Rs φ hφk (St.pointWord (l :: Λ) x P) hmem = mapCoeffsPoint Rs φ hφk (St.B.transportedPoint ha)
          (St.B.transportedPoint_mem_seriesWithCoeffsIn Rs ha hm hcR hUR hlc) := by
        congr 1
      rw [e2, e1, pointWord_cons, St.pointStep_of_isAdmissible ha']
      refine St.B.transportedPoint_congr hφQ ?_ _ _
      funext i
      induction i using Fin.lastCases with
      | last =>
        simp only [c, constParams_last]
        rw [mapCoeffsIn_teichmullerHom Rs φ (hRaeval l.2).1, (hRaeval l.2).2]
      | cast i =>
        simp only [c, constParams_castSucc]
        exact (mapCoeffsIn_teichmullerHom Rs φ (hxR (l.1 i))).trans (congrArg TeichmullerSeries.teichmullerHom (hxφ _))

theorem isNear_mapCoeffsPoint {Q₁ Q₂ : K →ₐ[k] OfResidueField κ} (h₁ : Q₁ ∈ pointsOver k κ v) (h₂ : Q₂ ∈ pointsOver k κ v)
    (hm₁ : ∀ f, Q₁ f ∈ seriesWithCoeffsIn Rs) (hm₂ : ∀ f, Q₂ f ∈ seriesWithCoeffsIn Rs) (hn : IsNear Q₁ Q₂)
    (h₁' : mapCoeffsPoint Rs φ hφk Q₁ hm₁ ∈ pointsOver k κ v) :
    IsNear (mapCoeffsPoint Rs φ hφk Q₁ hm₁) (mapCoeffsPoint Rs φ hφk Q₂ hm₂) := by
  obtain ⟨θ, hθ, h⟩ := hn
  refine ⟨θ, hθ, fun f => ?_⟩
  rw [mapCoeffsPoint_apply, mapCoeffsPoint_apply, ← map_sub]
  refine (norm_mapCoeffsIn_le Rs φ _).trans ?_
  change ‖Q₂ f - Q₁ f‖ ≤ θ * ‖mapCoeffsPoint Rs φ hφk Q₁ hm₁ f‖
  rw [h₁' f, ← h₁ f]
  exact h f

end WordSetup
end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
