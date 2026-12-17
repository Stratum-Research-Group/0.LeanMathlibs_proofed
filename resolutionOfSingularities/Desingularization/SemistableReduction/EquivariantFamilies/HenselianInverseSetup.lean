import Desingularization.SemistableReduction.EquivariantFamilies.EndPointEvaluation
import Desingularization.SemistableReduction.EquivariantFamilies.HenselSolutionClosure
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.MoveChain
universe u x

theorem coeff_zero_apply_of_mem_grTrivialAut {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hg : g ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {z : Desingularization.AbsorbingWords.RealHahnSeries κ} (hz : ‖z‖ ≤ 1) : (g z).coeff 0 = z.coeff 0 := by
  by_cases z0 : z = 0
  · rw [z0, map_zero]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_norm_sub_lt_one ((hg z z0).trans_le hz)

theorem existsSetupWithHenselianInverse : ExistsSetupWithHenselianInverse.{u, x} := by
  intro k K κ _ _ _ _ _ _ _ hinf v v' hv I N n E _ _ _ T S hc hH i₀ j₀ R ρ ρi _ _ hρ M sh hbal
    hsh hZ
  classical
  obtain ⟨P₀, hP₀⟩ := hZ
  have hLabelEqResidueImage : (S.L (S.xi (Desingularization.AbsorbingWords.mkPointClassOver P₀ hP₀)) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage P₀ := hc.2.1 P₀ hP₀
  have hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (Desingularization.AbsorbingWords.residueFieldImage P₀) := by rw [← hLabelEqResidueImage]; exact S.L_fin _
  obtain ⟨w, hw⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf hB (Fin (M * N) ⊕ Fin N)
  set α₀ : Fin (M * N) → κ := w ∘ Sum.inl
  set dv : Fin N → κ := w ∘ Sum.inr
  have hgenB : Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi (Desingularization.AbsorbingWords.mkPointClassOver P₀ hP₀))) fun i j => α₀ (finProdFinEquiv (i, j)) := by
    have := hw.comp (fun x : Fin M × Fin N => Sum.inl (finProdFinEquiv (x.1, x.2)))
      (fun a b e => by simpa using e)
    rw [Desingularization.AbsorbingWords.IsGenericFamilyOver, hLabelEqResidueImage]; exact this
  obtain ⟨hall, -⟩ := hsh _ _ hgenB
  obtain ⟨hleg, hxi⟩ := hall (dv j₀)
  have hw' : Desingularization.AbsorbingWords.IsGenericOver k (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) dv := by
    have := (Desingularization.AbsorbingWords.isGenericOver_sumElim_iff hB (a := α₀) (b := dv)).1 (by rwa [Sum.elim_comp_inl_inr])
    exact this.2
  have hB' : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) := hB.union (Desingularization.AbsorbingWords.isRkFinite_range _ α₀)
  have hB₀ : (residueBoundField P₀ α₀ : Set κ) ⊆ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).closure (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) := by
    have h : residueBoundField P₀ α₀ ≤ IntermediateField.adjoin k (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) :=
      sup_le (fun c hc => IntermediateField.subset_adjoin k _ (Or.inl hc))
        (IntermediateField.adjoin.mono _ _ _ subset_union_right)
    exact subset_trans (SetLike.coe_subset_coe.2 h) (Desingularization.AbsorbingWords.adjoin_subset_algebraicMatroid_closure _)
  have hdv : ∀ y : Desingularization.AbsorbingWords.PointClassOver k κ v, S.L (S.xi y) ≤ residueBoundField P₀ α₀ → S.IsLegal y dv := fun y hy =>
    S.isLegal_of_isGenericOver hw' hB' (subset_trans hy hB₀)
  have hL0 : S.L (S.xi (Desingularization.AbsorbingWords.mkPointClassOver P₀ hP₀)) ≤ residueBoundField P₀ α₀ := fun c hc => by
    have : c ∈ Desingularization.AbsorbingWords.residueFieldImage P₀ := by rw [← hLabelEqResidueImage]; exact hc
    exact le_sup_left (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀) this
  obtain ⟨W₀, hW₀, hcl, -, hch⟩ := exists_isMoveChain_of_isLegalShape R hc α₀ dv hdv sh P₀ hP₀ hleg hL0
  have hsg : Desingularization.AbsorbingWords.SameGraded P₀ W₀ := by
    have h1 : S.xi (Desingularization.AbsorbingWords.mkPointClassOver W₀ hW₀) = S.xi (Desingularization.AbsorbingWords.mkPointClassOver P₀ hP₀) := by rw [hcl]; exact hxi
    rw [hc.1, hc.1] at h1
    exact (Quotient.exact h1).symm
  have hgauss : Desingularization.AbsorbingWords.IsGaussPoint P₀ (constantParameters α₀ (dv j₀)) := by
    refine Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (norm_constantParameters_le_one α₀ (dv j₀)) ?_
    let gi : Fin (M * N + 1) → Fin (M * N) ⊕ Fin N := fun i => Fin.lastCases (Sum.inr j₀) Sum.inl i
    have hgi : Function.Injective gi := by
      intro a b e
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
        simp_all [gi]
    have e : (fun i => (constantParameters α₀ (dv j₀) i).coeff 0) = w ∘ gi := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [gi, constantParameters_last, dv]
      | cast i => simp [gi, constantParameters_castSucc, α₀]
    rw [e]
    exact (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀)).1 (hw.comp gi hgi)
  have hgen' : Desingularization.AbsorbingWords.IsGenericOver k (Desingularization.AbsorbingWords.residueFieldImage P₀) (Fin.snoc (α := fun _ => κ) α₀ (dv j₀)) := by
    have e : (Fin.snoc (α := fun _ => κ) α₀ (dv j₀)) = fun i => (constantParameters α₀ (dv j₀) i).coeff 0 := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [constantParameters_last]
      | cast i => simp [constantParameters_castSucc]
    rw [e]
    exact (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀)).2 (Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint hgauss)
  have hPv' : ∀ f, ‖P₀ f‖ = v' f := fun f => (hP₀ f).trans (hv f)
  let G : GaussPointContext k κ v v' (M * N) := ⟨P₀, α₀, dv j₀, hv, hPv', hgauss⟩
  have hOK₀ : IsOverWithResidues (v := v) P₀ α₀ P₀ := ⟨hP₀, fun c hc' => by
    rw [← hLabelEqResidueImage] at hc'; exact hL0 hc'⟩
  have hG₀ : G.MapsIntegerToAdmissible P₀ := fun f hf => by
    have hf' : v' f ≤ 1 := by have h := hf; rw [hv] at h; exact_mod_cast h
    exact G.basePoint_mem ⟨f, hf'⟩
  have hGW : G.MapsIntegerToAdmissible W₀ := mapsIntegerToAdmissible_of_isMoveChain G hH ρ ρi hρ (dv := dv) rfl sh P₀ W₀ hch hOK₀ hG₀
  let w' : Fin (M * N + N) → κ := w ∘ finSumFinEquiv.symm
  have hgw : Desingularization.AbsorbingWords.IsGaussPoint P₀ fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (w' i) := by
    refine Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) ?_
    simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]
    exact (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀)).1 (hw.comp _ finSumFinEquiv.symm.injective)
  obtain ⟨γ, hγG, hγP, hγw⟩ := exists_grTrivialAut_comp_eq_of_sameGraded w' hgw hsg
  have hγn : ∀ x, ‖γ x‖ = ‖x‖ := Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hγG
  have hγα : ∀ i, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) = Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i) := fun i => by
    have := hγw (Fin.castAdd N i)
    simpa [w', α₀] using this
  have hγd : ∀ m, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)) = Desingularization.AbsorbingWords.RealHahnSeries.C (dv m) := fun m => by
    have := hγw (Fin.natAdd (M * N) m)
    simpa [w', dv] using this
  have hγi : γ.symm ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).inv_mem hγG
  have hγin : ∀ x, ‖γ.symm x‖ = ‖x‖ := Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hγi
  have hγiα : ∀ i, γ.symm (Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) = Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i) := fun i => by
    conv_lhs => rw [← hγα i]
    exact γ.symm_apply_apply _
  have hγid : ∀ m, γ.symm (Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)) = Desingularization.AbsorbingWords.RealHahnSeries.C (dv m) := fun m => by
    conv_lhs => rw [← hγd m]
    exact γ.symm_apply_apply _
  have hγPc : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P₀ = W₀ := AlgHom.ext hγP
  have hγW : (γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W₀ = P₀ := by
    rw [← hγPc]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  set W₀' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := (γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P₀ with hW₀'
  have hOKmap : ∀ Q, IsOverWithResidues (v := v) P₀ α₀ Q → IsOverWithResidues (v := v) P₀ α₀ ((γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) :=
    fun Q hQ => ⟨fun f => (hγin _).trans (hQ.1 f), fun c ⟨f, hf, e⟩ => by
      have hf' : ‖Q f‖ ≤ 1 := by rw [← hγin]; exact hf
      refine hQ.2 ⟨f, hf', ?_⟩
      rw [e]; exact coeff_zero_apply_of_mem_grTrivialAut hγi hf'⟩
  have hch' : IsMoveChain T i₀ α₀ dv (IsOverWithResidues (v := v) P₀ α₀) (invWord sh) P₀ W₀' := by
    have := isMoveChain_algEquiv_comp γ.symm hγin hγiα hγid hOKmap _ _ _ (isMoveChain_invWord sh P₀ W₀ hOK₀ hch)
    rwa [hγW] at this
  have hGW' : G.MapsIntegerToAdmissible W₀' := mapsIntegerToAdmissible_of_isMoveChain G hH ρ ρi hρ (dv := dv) rfl _ P₀ W₀' hch' hOK₀ hG₀
  obtain ⟨A₀, hA₀, hgen⟩ := exists_finset_adjoin_eq_div k K v
  obtain ⟨U₀, hU, hallU⟩ := G.exists_common_isAdmissibleDenominator (A₀.image W₀ ∪ A₀.image W₀') (fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hGW a (hA₀ a ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hGW' a (hA₀ a ha))
  set Ũ : MvPolynomial (Fin (M * N)) K := map v'.integer.subtype U₀ with hŨ
  have hUe : rename Fin.castSucc Ũ = map v'.integer.subtype (rename Fin.castSucc U₀) :=
    (map_rename _ _ _).symm
  have hnormU : ‖evalAtPoint P₀ (constantParameters α₀ (dv j₀)) (rename Fin.castSucc Ũ)‖ = 1 := by
    have := G.evalAtBase_rename_eq_evalAtPoint U₀; rw [← this]; exact hU
  have adm : IsAdmissible v (rename Fin.castSucc Ũ) P₀ (constantParameters α₀ (dv j₀)) := ⟨hP₀, norm_constantParameters_le_one α₀ (dv j₀), hnormU⟩
  have memT : ∀ x ∈ A₀.image W₀ ∪ A₀.image W₀',
      x ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constantParameters α₀ (dv j₀)) adm.evalAtPoint_ne_zero) := fun x hx => by
    obtain ⟨g, hg, rfl⟩ := hallU x hx
    exact TransportedPoint.isHenselianFunction_apply_mem_rangeClosure hv hUe adm hgauss hg
  have hfrac : ∀ W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ a ∈ A₀, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀
      (constantParameters α₀ (dv j₀)) adm.evalAtPoint_ne_zero)) → ∀ z : K, ∃ a b : K,
      W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constantParameters α₀ (dv j₀)) adm.evalAtPoint_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constantParameters α₀ (dv j₀)) adm.evalAtPoint_ne_zero) ∧ b ≠ 0 ∧ z = a / b :=
    fun W hWA z => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hgen z
      have hle : Algebra.adjoin k (A₀ : Set K) ≤ (closureSubalgebra P₀ (constantParameters α₀ (dv j₀)) adm.evalAtPoint_ne_zero).comap W :=
        Algebra.adjoin_le fun x hx => hWA x hx
      exact ⟨a, b, hle ha, hle hb, hb0, rfl⟩
  have frac := hfrac W₀ fun a ha => memT _ (Finset.mem_union_left _ (Finset.mem_image_of_mem W₀ ha))
  have frac' := hfrac W₀' fun a ha =>
    memT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem W₀' ha))
  let B : SeriesEvaluationOnClosure.BaseData k κ v (rename Fin.castSucc Ũ) :=
    { P₀ := P₀, c₀ := constantParameters α₀ (dv j₀), adm := adm, gauss := hgauss, W₀ := W₀, sg := hsg,
      frac := frac }
  let St : WordBaseData S R sh := ⟨Ũ, B, α₀, dv j₀, rfl, hP₀, hW₀, hgen', hcl⟩
  have sg' : Desingularization.AbsorbingWords.SameGraded P₀ W₀' := fun f hf => hγi (P₀ f) ((map_ne_zero _).2 hf)
  let B' := withEndPoint B W₀' sg' frac'
  have hc₀ : ∀ i, γ (B.c₀ i) = B.c₀ i := fun i => by
    induction i using Fin.lastCases with
    | last => show γ (constantParameters α₀ (dv j₀) _) = constantParameters α₀ (dv j₀) _; rw [constantParameters_last]; exact hγd j₀
    | cast i => show γ (constantParameters α₀ (dv j₀) _) = constantParameters α₀ (dv j₀) _; rw [constantParameters_castSucc]; exact hγα i
  have hγW' : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W₀' = P₀ := AlgHom.ext fun f => γ.apply_symm_apply _
  obtain ⟨hb1, hb2⟩ := transportedPoint_withEndPoint_eq_basePoint_of_isometry B W₀' sg' frac' γ hγn hc₀ hγPc hγW'
  refine ⟨St, U₀, rfl, B', A₀, rfl, rfl, ⟨fun a ha => ?_, hgen⟩, fun f hf => ⟨?_, ?_⟩,
    fun Q c h => ⟨fun h' => withEndPoint_transportedPoint_eq_self_of_basePoint B W₀' sg' frac' hb1 h h',
      fun h' => withEndPoint_transportedPoint_eq_self_of_basePoint B' W₀ hsg frac hb2 h h'⟩, ?_⟩
  · have := hA₀ a ha; rw [hv] at this; exact_mod_cast this
  · exact hallU _ (Finset.mem_union_left _ (Finset.mem_image_of_mem W₀ hf))
  · exact hallU _ (Finset.mem_union_right _ (Finset.mem_image_of_mem W₀' hf))
  · intro f hχ hΦ
    choose χ hχ using hχ
    obtain ⟨e1, e2⟩ := mul_wordWeight_of_isMoveChain (OK := IsOverWithResidues (v := v) P₀ α₀) (fun Q hQ => hQ.1) hχ hΦ sh P₀ W₀ hP₀ hch
    rw [← wordWeight_true_eq_false_of_isBalanced χ α₀ hbal] at e1
    have hW : W₀ f = P₀ f := by
      by_cases f0 : f = 0
      · rw [f0, map_zero, map_zero]
      · exact mul_right_cancel₀ (e2 f0) e1
    refine ⟨hW, ?_⟩
    have h1 : γ (P₀ f) = P₀ f := (hγP f).trans hW
    show γ.symm (P₀ f) = P₀ f
    calc γ.symm (P₀ f) = γ.symm (γ (P₀ f)) := by rw [h1]
      _ = P₀ f := γ.symm_apply_apply _

end Desingularization.SemistableReduction.EquivariantActions
