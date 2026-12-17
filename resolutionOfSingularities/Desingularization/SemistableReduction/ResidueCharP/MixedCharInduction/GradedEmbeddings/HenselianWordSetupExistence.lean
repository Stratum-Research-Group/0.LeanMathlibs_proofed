import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianSetup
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SameLeadingTerms
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EndPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalToClosure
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianWordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordExtensionSpecialization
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
open Set
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding ExistsHenselianSetupTwoGrounds RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.norm_C_le_one ParamPoint.apply_pointWithInverse_mem_rangeClosure EvalOnClosure.BaseData CoeffsInBaseField CoeffsInBaseField.isGaussPoint_of_algebraicIndependent CoeffsInBaseField.algebraicIndependent_of_isGaussPoint PointClass coeff_zero_apply_eq_of_mem_gradedTrivial existsHenselianSetupTwoGrounds residueFieldImage pointClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding IsAdmissible residueFieldAdjoin WordBaseData admissibleSubalgebra paramsOfConst paramsOfConst_castSucc paramsOfConst_last evalAt awayLift norm_paramsOfConst_le_one
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass hiding coeff_zero_eq_of_norm_sub_lt_one
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains hiding MoveChain GaussPointContext IsPointWithResidueIn transformedPoint_withEndPoint_eq_basePoint_of_isometry exists_moveChain_of_isLegalShape mapsIntegersToAdmissibleSubring_of_moveChain moveChain_comp_algEquiv moveChain_inverseWord moveChain_apply_mul_prodLetterWeights exists_algEquiv_gradedTrivial_comp_eq transformedPoint_withEndPoint_transformedPoint prodLetterWeights_eq_of_isBalanced withEndPoint
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues
universe u x

theorem coeff_zero_apply_of_mem_gradedTrivial {k κ : Type*} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] {g : OfResidueField κ ≃ₐ[k] OfResidueField κ}
    (hg : g ∈ gradedTrivial k (OfResidueField κ)) {z : OfResidueField κ} (hz : ‖z‖ ≤ 1) : (g z).coeff 0 = z.coeff 0 := by
  by_cases z0 : z = 0
  · rw [z0, map_zero]
  exact Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one ((hg z z0).trans_le hz)

theorem existsWordSetupWithHenselianValues : ExistsWordSetupWithHenselianValues.{u, x} := by
  intro k₀ k K κ _ _ _ _ _ _ _ _ _ _ hT hinf v v' hv I N n E _ _ _ T S hc hH i₀ j₀ R ρ ρi _ _ hρ M sh hbal
    hsh hZ
  classical
  obtain ⟨P₀, hP₀⟩ := hZ
  have hLabelEqResidueImage : (S.L (S.xi (toPointClass P₀ hP₀)) : Set κ) = residueImage P₀ := hc.2.1 P₀ hP₀
  have hB : (AlgebraicMatroid.algebraicMatroid k₀ κ).IsRkFinite (residueImage P₀) := by rw [← hLabelEqResidueImage]; exact S.L_fin _
  obtain ⟨w, hw⟩ := exists_isGeneric hinf hB (Fin (M * N) ⊕ Fin N)
  set α₀ : Fin (M * N) → κ := w ∘ Sum.inl
  set dv : Fin N → κ := w ∘ Sum.inr
  have hgenB : IsGenericBlock k₀ (S.L (S.xi (toPointClass P₀ hP₀))) fun i j => α₀ (finProdFinEquiv (i, j)) := by
    have := hw.comp (fun x : Fin M × Fin N => Sum.inl (finProdFinEquiv (x.1, x.2)))
      (fun a b e => by simpa using e)
    rw [IsGenericBlock, hLabelEqResidueImage]; exact this
  obtain ⟨hall, -⟩ := hsh _ _ hgenB
  obtain ⟨hleg, hxi⟩ := hall (dv j₀)
  have hw' : IsGeneric k₀ (residueImage P₀ ∪ range α₀) dv := by
    have := (isGeneric_sumElim_iff hB (a := α₀) (b := dv)).1 (by rwa [Sum.elim_comp_inl_inr])
    exact this.2
  have hB' : (AlgebraicMatroid.algebraicMatroid k₀ κ).IsRkFinite (residueImage P₀ ∪ range α₀) := hB.union (isRkFinite_range _ α₀)
  have hB₀ : (residueBound P₀ α₀ : Set κ) ⊆ (AlgebraicMatroid.algebraicMatroid k₀ κ).closure (residueImage P₀ ∪ range α₀) := by
    have h : residueBound P₀ α₀ ≤ IntermediateField.adjoin k₀ (residueImage P₀ ∪ range α₀) :=
      sup_le (fun c hc => IntermediateField.subset_adjoin k₀ _ (Or.inl hc))
        (IntermediateField.adjoin.mono _ _ _ subset_union_right)
    exact subset_trans (SetLike.coe_subset_coe.2 h) (adjoin_subset_closure _)
  have hdv : ∀ y : PointClass k κ v, S.L (S.xi y) ≤ residueBound P₀ α₀ → S.IsLegal y dv := fun y hy =>
    S.isLegal_of_isGeneric hw' hB' (subset_trans hy hB₀)
  have hL0 : S.L (S.xi (toPointClass P₀ hP₀)) ≤ residueBound P₀ α₀ := fun c hc => by
    have : c ∈ residueImage P₀ := by rw [← hLabelEqResidueImage]; exact hc
    exact le_sup_left (a := hT.residueFieldOfPoint P₀) this
  obtain ⟨W₀, hW₀, hcl, -, hch⟩ := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.exists_moveChain_of_isLegalShape R hc α₀ dv hdv sh P₀ hP₀ hleg hL0
  have hsg : HasSameLeadingTerms P₀ W₀ := by
    have h1 : S.xi (toPointClass W₀ hW₀) = S.xi (toPointClass P₀ hP₀) := by rw [hcl]; exact hxi
    rw [hc.1, hc.1] at h1
    exact (Quotient.exact h1).symm
  have hgauss : IsGaussPoint P₀ (constParams α₀ (dv j₀)) := by
    refine CompatibleResidueGround.isGaussPoint_of_algebraicIndependent (norm_constParams_le_one α₀ (dv j₀)) ?_
    let gi : Fin (M * N + 1) → Fin (M * N) ⊕ Fin N := fun i => Fin.lastCases (Sum.inr j₀) Sum.inl i
    have hgi : Function.Injective gi := by
      intro a b e
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp_all [gi]
    have e : (fun i => (constParams α₀ (dv j₀) i).coeff 0) = w ∘ gi := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [gi, constParams_last, dv]
      | cast i => simp [gi, constParams_castSucc, α₀]
    rw [e]
    exact (isGeneric_intermediateField_iff_algebraicIndependent (hT.residueFieldOfPoint P₀)).1 (hw.comp gi hgi)
  have hgen' : IsGeneric k₀ (residueImage P₀) (Fin.snoc (α := fun _ => κ) α₀ (dv j₀)) := by
    have e : (Fin.snoc (α := fun _ => κ) α₀ (dv j₀)) = fun i => (constParams α₀ (dv j₀) i).coeff 0 := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [constParams_last]
      | cast i => simp [constParams_castSucc]
    rw [e]
    exact (isGeneric_intermediateField_iff_algebraicIndependent (hT.residueFieldOfPoint P₀)).2 (CompatibleResidueGround.algebraicIndependent_of_isGaussPoint hgauss)
  have hPv' : ∀ f, ‖P₀ f‖ = v' f := fun f => (hP₀ f).trans (hv f)
  let G : GaussPointData k κ v v' (M * N) := ⟨P₀, α₀, dv j₀, hv, hPv', hgauss⟩
  have hOK₀ : IsOverWithBoundedResidues (v := v) P₀ α₀ P₀ := ⟨hP₀, fun c hc' => by
    rw [← hLabelEqResidueImage] at hc'; exact hL0 hc'⟩
  have hG₀ : G.IsAdmissibleOnIntegers P₀ := fun f hf => by
    have hf' : v' f ≤ 1 := by have h := hf; rw [hv] at h; exact_mod_cast h
    exact G.basePoint_mem ⟨f, hf'⟩
  have hGW : G.IsAdmissibleOnIntegers W₀ := isAdmissibleOnIntegers_of_moveChain G hH ρ ρi hρ (dv := dv) rfl sh P₀ W₀ hch hOK₀ hG₀
  let w' : Fin (M * N + N) → κ := w ∘ finSumFinEquiv.symm
  have hgw : IsGaussPoint P₀ fun i => TeichmullerSeries.teichmullerHom (w' i) := by
    refine CompatibleResidueGround.isGaussPoint_of_algebraicIndependent (fun i => TeichmullerSeries.norm_teichmullerHom_le_one _) ?_
    simp only [TeichmullerSeries.coeff_teichmullerHom_zero]
    exact (isGeneric_intermediateField_iff_algebraicIndependent (hT.residueFieldOfPoint P₀)).1 (hw.comp _ finSumFinEquiv.symm.injective)
  obtain ⟨γ, hγG, hγP, hγw⟩ := exists_gradedTrivial_map_eq_of_hasSameLeadingTerms w' hgw hsg
  have hγn : ∀ x, ‖γ x‖ = ‖x‖ := gradedTrivial_le_isometries hγG
  have hγα : ∀ i, γ (TeichmullerSeries.teichmullerHom (α₀ i)) = TeichmullerSeries.teichmullerHom (α₀ i) := fun i => by
    have := hγw (Fin.castAdd N i)
    simpa [w', α₀] using this
  have hγd : ∀ m, γ (TeichmullerSeries.teichmullerHom (dv m)) = TeichmullerSeries.teichmullerHom (dv m) := fun m => by
    have := hγw (Fin.natAdd (M * N) m)
    simpa [w', dv] using this
  have hγi : γ.symm ∈ gradedTrivial k (OfResidueField κ) := (gradedTrivial k (OfResidueField κ)).inv_mem hγG
  have hγin : ∀ x, ‖γ.symm x‖ = ‖x‖ := gradedTrivial_le_isometries hγi
  have hγiα : ∀ i, γ.symm (TeichmullerSeries.teichmullerHom (α₀ i)) = TeichmullerSeries.teichmullerHom (α₀ i) := fun i => by
    conv_lhs => rw [← hγα i]
    exact γ.symm_apply_apply _
  have hγid : ∀ m, γ.symm (TeichmullerSeries.teichmullerHom (dv m)) = TeichmullerSeries.teichmullerHom (dv m) := fun m => by
    conv_lhs => rw [← hγd m]
    exact γ.symm_apply_apply _
  have hγPc : (γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp P₀ = W₀ := AlgHom.ext hγP
  have hγW : (γ.symm : OfResidueField κ →ₐ[k] OfResidueField κ).comp W₀ = P₀ := by
    rw [← hγPc]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  set W₀' : K →ₐ[k] OfResidueField κ := (γ.symm : OfResidueField κ →ₐ[k] OfResidueField κ).comp P₀ with hW₀'
  have hOKmap : ∀ Q, IsOverWithBoundedResidues (v := v) P₀ α₀ Q → IsOverWithBoundedResidues (v := v) P₀ α₀ ((γ.symm : OfResidueField κ →ₐ[k] OfResidueField κ).comp Q) :=
    fun Q hQ => ⟨fun f => (hγin _).trans (hQ.1 f), fun c ⟨f, hf, e⟩ => by
      have hf' : ‖Q f‖ ≤ 1 := by rw [← hγin]; exact hf
      refine hQ.2 ⟨f, hf', ?_⟩
      rw [e]; exact coeff_zero_apply_of_mem_gradedTrivial hγi hf'⟩
  have hch' : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.MoveChain T i₀ α₀ dv (IsOverWithBoundedResidues (v := v) P₀ α₀) (inverseWord sh) P₀ W₀' := by
    have := moveChain_map γ.symm hγin hγiα hγid hOKmap _ _ _ (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.moveChain_inverseWord sh P₀ W₀ hOK₀ hch)
    rwa [hγW] at this
  have hGW' : G.IsAdmissibleOnIntegers W₀' := isAdmissibleOnIntegers_of_moveChain G hH ρ ρi hρ (dv := dv) rfl _ P₀ W₀' hch' hOK₀ hG₀
  obtain ⟨A₀, hA₀, hgen⟩ := exists_finset_le_one_eq_div_adjoin k K v
  obtain ⟨U₀, hU, hallU⟩ := G.exists_isAdmissibleDenominator_isHenselianValue (A₀.image W₀ ∪ A₀.image W₀') (fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hGW a (hA₀ a ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hGW' a (hA₀ a ha))
  set Ũ : MvPolynomial (Fin (M * N)) K := map v'.integer.subtype U₀ with hŨ
  have hUe : rename Fin.castSucc Ũ = map v'.integer.subtype (rename Fin.castSucc U₀) :=
    (map_rename _ _ _).symm
  have hnormU : ‖Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.evalAt P₀ (constParams α₀ (dv j₀)) (rename Fin.castSucc Ũ)‖ = 1 := by
    have := G.evalAtBase_rename_eq_evalAt U₀; rw [← this]; exact hU
  have adm : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation.IsAdmissible v (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) := ⟨hP₀, norm_constParams_le_one α₀ (dv j₀), hnormU⟩
  have memT : ∀ x ∈ A₀.image W₀ ∪ A₀.image W₀',
      x ∈ rangeClosure (localizationLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) := fun x hx => by
    obtain ⟨g, hg, rfl⟩ := hallU x hx
    exact PointTransport.apply_pointWithInverse_mem_rangeClosure hv hUe adm hgauss hg
  have hfrac : ∀ W : K →ₐ[k] OfResidueField κ, (∀ a ∈ A₀, W a ∈ rangeClosure (localizationLift (rename Fin.castSucc Ũ) P₀
      (constParams α₀ (dv j₀)) adm.evalAt_ne_zero)) → ∀ z : K, ∃ a b : K,
      W a ∈ rangeClosure (localizationLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) ∧
      W b ∈ rangeClosure (localizationLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b :=
    fun W hWA z => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hgen z
      have hle : Algebra.adjoin k (A₀ : Set K) ≤ (closureSubalgebra P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero).comap W :=
        Algebra.adjoin_le fun x hx => hWA x hx
      exact ⟨a, b, hle ha, hle hb, hb0, rfl⟩
  have frac := hfrac W₀ fun a ha => memT _ (Finset.mem_union_left _ (Finset.mem_image_of_mem W₀ ha))
  have frac' := hfrac W₀' fun a ha =>
    memT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem W₀' ha))
  let B : ClosureEvaluation.BaseData k κ v (rename Fin.castSucc Ũ) :=
    { P₀ := P₀, c₀ := constParams α₀ (dv j₀), adm := adm, gauss := hgauss, W₀ := W₀, sg := hsg,
      frac := frac }
  let St : WordSetup S R sh := ⟨Ũ, B, α₀, dv j₀, rfl, hP₀, hW₀, hgen', hcl⟩
  have sg' : HasSameLeadingTerms P₀ W₀' := fun f hf => hγi (P₀ f) ((map_ne_zero _).2 hf)
  let B' := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianValues.withEndPoint B W₀' sg' frac'
  have hc₀ : ∀ i, γ (B.c₀ i) = B.c₀ i := fun i => by
    induction i using Fin.lastCases with
    | last => show γ (constParams α₀ (dv j₀) _) = constParams α₀ (dv j₀) _; rw [constParams_last]; exact hγd j₀
    | cast i => show γ (constParams α₀ (dv j₀) _) = constParams α₀ (dv j₀) _; rw [constParams_castSucc]; exact hγα i
  have hγW' : (γ : OfResidueField κ →ₐ[k] OfResidueField κ).comp W₀' = P₀ := AlgHom.ext fun f => γ.apply_symm_apply _
  obtain ⟨hb1, hb2⟩ := transportedPoint_eq_basePoint_of_isometry B W₀' sg' frac' γ hγn hc₀ hγPc hγW'
  refine ⟨St, U₀, rfl, B', A₀, rfl, rfl, ⟨fun a ha => ?_, hgen⟩, fun f hf => ⟨?_, ?_⟩,
    fun Q c h => ⟨fun h' => transportedPoint_withEndPoint_transportedPoint B W₀' sg' frac' hb1 h h',
      fun h' => transportedPoint_withEndPoint_transportedPoint B' W₀ hsg frac hb2 h h'⟩, ?_⟩
  · have := hA₀ a ha; rw [hv] at this; exact_mod_cast this
  · exact hallU _ (Finset.mem_union_left _ (Finset.mem_image_of_mem W₀ hf))
  · exact hallU _ (Finset.mem_union_right _ (Finset.mem_image_of_mem W₀' hf))
  · intro f hχ hΦ
    choose χ hχ using hχ
    obtain ⟨e1, e2⟩ := moveChain_apply_mul_letterWeightProd (OK := IsOverWithBoundedResidues (v := v) P₀ α₀) (fun Q hQ => hQ.1) hχ hΦ sh P₀ W₀ hP₀ hch
    rw [← letterWeightProd_eq_of_isBalanced χ α₀ hbal] at e1
    have hW : W₀ f = P₀ f := by
      by_cases f0 : f = 0
      · rw [f0, map_zero, map_zero]
      · exact mul_right_cancel₀ (e2 f0) e1
    refine ⟨hW, ?_⟩
    have h1 : γ (P₀ f) = P₀ f := (hγP f).trans hW
    show γ.symm (P₀ f) = P₀ f
    calc γ.symm (P₀ f) = γ.symm (γ (P₀ f)) := by rw [h1]
      _ = P₀ f := γ.symm_apply_apply _

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
