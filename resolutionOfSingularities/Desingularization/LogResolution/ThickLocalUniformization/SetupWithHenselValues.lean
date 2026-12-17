import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionValues
import Desingularization.LogResolution.ThickLocalUniformization.SetupWithHenselValuesDefs
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open Set MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.HenselianValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
  Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves
universe u x

theorem existsSetupWithHenselValues : ExistsSetupWithHenselValues.{u, x} := by
  intro k g K κ _ _ _ _ _ _ _ _ _ _ _ p _ _ e tay ι₀ hcard v v' hv hvg I N n E _ _ _ T S hc hθ hH i₀ j₀ R ρ ρi _ _ hgr1 hgr2
    hρ M sh hbal hsh hZ
  classical
  have hgr := And.intro hgr1 hgr2
  obtain ⟨P₀, hP₀, hP₀g⟩ := hZ
  have : CharP g p := charP_of_injective_algebraMap (algebraMap k g).injective p
  simp only [Cardinal.lift_id] at hcard
  have hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ := by
    have hκ : Cardinal.aleph0 < Cardinal.mk κ := (le_max_right _ _).trans_lt hcard
    have e1 : Cardinal.mk ι₀.fieldRange ≤ Cardinal.mk K :=
      Cardinal.mk_le_of_injective (f := fun c => algebraMap g K ((AlgEquiv.ofInjectiveField ι₀).symm c))
        fun a b hab => (AlgEquiv.ofInjectiveField ι₀).symm.injective ((algebraMap g K).injective hab)
    exact not_isRkFinite_univ_of_card_lt hκ (e1.trans_lt ((le_max_left _ _).trans_lt hcard))
  have hFieldEqResidueImage : (S.L (S.xi (pointClass v P₀ hP₀ hP₀g)) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage P₀ := hc.2.1 P₀ hP₀ hP₀g
  have hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.residueFieldImage P₀) := by rw [← hFieldEqResidueImage]; exact S.L_fin _
  obtain ⟨w, hw⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf hB (Fin (M * N) ⊕ Fin N)
  set α₀ : Fin (M * N) → κ := w ∘ Sum.inl
  set dv : Fin N → κ := w ∘ Sum.inr
  have hgenB : Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi (pointClass v P₀ hP₀ hP₀g))) fun i j => α₀ (finProdFinEquiv (i, j)) := by
    have := hw.comp (fun x : Fin M × Fin N => Sum.inl (finProdFinEquiv (x.1, x.2)))
      (fun a b e => by simpa using e)
    rw [Desingularization.AbsorbingWords.IsGenericFamilyOver, hFieldEqResidueImage]; exact this
  obtain ⟨hall, -⟩ := hsh _ _ hgenB
  obtain ⟨hleg, hxi⟩ := hall (dv j₀)
  have hw' : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) dv := by
    have := (Desingularization.AbsorbingWords.isGenericOver_sumElim_iff hB (a := α₀) (b := dv)).1 (by rwa [Sum.elim_comp_inl_inr])
    exact this.2
  have hB' : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.residueFieldImage P₀ ∪ range α₀) := hB.union (Desingularization.AbsorbingWords.isRkFinite_range _ α₀)
  have hdv : ∀ y : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PointClassOver K v ι₀, S.L (S.xi y) ≤ Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.residueSubfieldOver hP₀g α₀ → S.IsLegal y dv := fun y hy =>
    S.isLegal_of_isGenericOver hw' hB' (subset_trans hy (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.residueBound_subset_closure (ι₀ := ι₀) P₀ α₀))
  have hL0 : S.L (S.xi (pointClass v P₀ hP₀ hP₀g)) ≤ Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.residueSubfieldOver hP₀g α₀ := fun c hc' => by
    have : c ∈ Desingularization.AbsorbingWords.residueFieldImage P₀ := by rw [← hFieldEqResidueImage]; exact hc'
    exact le_sup_left (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀) this
  obtain ⟨W₀, hW₀, hW₀g, hcl, -, hch⟩ := Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_moveChain_evalShape_of_hasResidueMap R hc hP₀g α₀ dv hdv sh P₀ hP₀ hP₀g hleg hL0
  have hsg : Desingularization.AbsorbingWords.SameGraded P₀ W₀ := by
    have h1 : S.xi (pointClass v W₀ hW₀ hW₀g) = S.xi (pointClass v P₀ hP₀ hP₀g) := by rw [hcl]; exact hxi
    have h2 := congrArg Subtype.val h1
    rw [hc.1, hc.1] at h2
    exact (Quotient.exact h2).symm
  have hgauss : Desingularization.AbsorbingWords.IsGaussPoint P₀ (constParams α₀ (dv j₀)) := by
    refine Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (norm_constParams_le_one α₀ (dv j₀)) ?_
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
    exact (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.isGenericOver_fieldRange_iff_algebraicIndependent hP₀g).1 (hw.comp gi hgi)
  have hgen' : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage P₀) (Fin.snoc (α := fun _ => κ) α₀ (dv j₀)) := by
    have e : (Fin.snoc (α := fun _ => κ) α₀ (dv j₀)) = fun i => (constParams α₀ (dv j₀) i).coeff 0 := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [constParams_last]
      | cast i => simp [constParams_castSucc]
    rw [e]
    exact (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.isGenericOver_fieldRange_iff_algebraicIndependent hP₀g).2 (Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint hgauss)
  have hPv' : ∀ f, ‖P₀ f‖ = v' f := fun f => (hP₀ f).trans (hv f)
  let G : GaussPointContext k κ v v' (M * N) := ⟨P₀, α₀, dv j₀, hv, hPv', hgauss, (algebraMap g K).fieldRange⟩
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hγ : PushedBall.IsFFiniteSubfield G.γg := by
    have := ρ.gr_ok.1
    rw [hgr.1] at this
    exact this
  have hle : G.γg.toSubring ≤ v'.integer := by
    rintro _ ⟨c, rfl⟩
    have := hvg c; rw [hv] at this
    show v' _ ≤ 1
    exact_mod_cast this
  have hL₀ : G.IsUniformlyLinkedOnGround P₀ := ⟨0, zero_lt_one, fun c _ => by show ‖P₀ c - P₀ c‖ ≤ 0; rw [sub_self, norm_zero]⟩
  have hOK₀ : IsOverWithResidueIn (v := v) P₀ α₀ P₀ := ⟨hP₀, fun c hc' => by
    rw [← hFieldEqResidueImage] at hc'; exact hL0 hc'⟩
  have hG₀ : G.IntegralValuesMem P₀ := fun f hf => by
    have hf' : v' f ≤ 1 := by have h := hf; rw [hv] at h; exact_mod_cast h
    exact G.basePoint_mem ⟨f, hf'⟩
  have hGW : G.IntegralValuesMem W₀ := Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.integralValuesMem_of_moveChain (g := g) G rfl hγ hle hH hθ ρ ρi hgr hρ (dv := dv) rfl sh P₀ W₀ hch hOK₀ hG₀ hL₀
  let w' : Fin (M * N + N) → κ := w ∘ finSumFinEquiv.symm
  have hgw : Desingularization.AbsorbingWords.IsGaussPoint P₀ fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (w' i) := by
    refine Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) ?_
    simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]
    exact (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.isGenericOver_fieldRange_iff_algebraicIndependent hP₀g).1 (hw.comp _ finSumFinEquiv.symm.injective)
  obtain ⟨γ, hγG, hγP, hγw⟩ := exists_grTrivialAut_comp_eq w' hgw hsg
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
  have hOKmap : ∀ Q, IsOverWithResidueIn (v := v) P₀ α₀ Q → IsOverWithResidueIn (v := v) P₀ α₀ ((γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) :=
    fun Q hQ => ⟨fun f => (hγin _).trans (hQ.1 f), fun c ⟨f, hf, e⟩ => by
      have hf' : ‖Q f‖ ≤ 1 := by rw [← hγin]; exact hf
      refine hQ.2 ⟨f, hf', ?_⟩
      rw [e]; exact Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.coeff_zero_apply_eq_of_mem_grTrivialAut hγi hf'⟩
  have hch' : MoveChain T i₀ α₀ dv (IsOverWithResidueIn (v := v) P₀ α₀) (invWord sh) P₀ W₀' := by
    have := moveChain_map γ.symm hγin hγiα hγid hOKmap _ _ _ (moveChain_invWord sh P₀ W₀ hOK₀ hch)
    rwa [hγW] at this
  have hGW' : G.IntegralValuesMem W₀' := Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.integralValuesMem_of_moveChain (g := g) G rfl hγ hle hH hθ ρ ρi hgr hρ (dv := dv) rfl _ P₀ W₀' hch' hOK₀ hG₀ hL₀
  have hW₀'Z : W₀' ∈ Desingularization.AbsorbingWords.pointsOver k κ v := fun f => (hγin _).trans (hP₀ f)
  obtain ⟨A₁, hA₁, hgen₁⟩ := exists_finset_le_one_eq_div_adjoin g K v
  set A₀ : Finset K := A₁ ∪ Finset.univ.image (fun b => algebraMap g K (tay.s b)) with hA₀def
  have hsA : ∀ b, algebraMap g K (tay.s b) ∈ A₀ := fun b =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hA₀ : ∀ a ∈ A₀, v a ≤ 1 := fun a ha => by
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hA₁ a ha
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
      rw [← hP₀ _]; exact (hP₀g _).1
  have hgen : ∀ z : K, ∃ a ∈ Algebra.adjoin g (A₀ : Set K), ∃ b ∈ Algebra.adjoin g (A₀ : Set K),
      b ≠ 0 ∧ z = a / b := fun z => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hgen₁ z
    have hm : Algebra.adjoin g (A₁ : Set K) ≤ Algebra.adjoin g (A₀ : Set K) :=
      Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left)
    exact ⟨a, hm ha, b, hm hb, hb0, rfl⟩
  obtain ⟨U₀, hU, hallU⟩ := G.exists_common_isAdmissibleDenominator (A₀.image W₀ ∪ A₀.image W₀') (fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hGW a (hA₀ a ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx; exact hGW' a (hA₀ a ha))
  set Ũ : MvPolynomial (Fin (M * N)) K := map v'.integer.subtype U₀ with hŨ
  have hUe : rename Fin.castSucc Ũ = map v'.integer.subtype (rename Fin.castSucc U₀) :=
    (map_rename _ _ _).symm
  have hnormU : ‖evalAt P₀ (constParams α₀ (dv j₀)) (rename Fin.castSucc Ũ)‖ = 1 := by
    have := G.evalAtBase_rename_eq_evalAt_map U₀; rw [← this]; exact hU
  have adm : LetterSetup.IsAdmissible v (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) := ⟨hP₀, norm_constParams_le_one α₀ (dv j₀), hnormU⟩
  have memT : ∀ x ∈ A₀.image W₀ ∪ A₀.image W₀',
      x ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) := fun x hx => by
    obtain ⟨g, hg, rfl⟩ := hallU x hx
    exact ClosureEvaluation.apply_pointAway_mem_rangeClosure hv hUe adm hgauss hg
  have hground : ∀ W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, W ∈ Desingularization.AbsorbingWords.pointsOver k κ v →
      (∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖W (algebraMap g K c) - P₀ (algebraMap g K c)‖ ≤ θ) →
      (∀ b, W (algebraMap g K (tay.s b)) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero)) →
      ∀ c : g, W (algebraMap g K c) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) :=
    fun W hW ⟨θ, hθ1, hθc⟩ hs c =>
      Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.map_mem_of_isClosed_of_norm_sub_le tay ((P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)) ((W : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K))
        (fun c => (hP₀g c).1)
        (fun c => show ‖W (algebraMap g K c)‖ ≤ 1 from ((hW _).trans (hP₀ _).symm).trans_le (hP₀g c).1)
        hθ1 hθc _ (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _)
        (fun c => show P₀ (algebraMap g K c) ∈ _ by
          have := evalAt_mem_rangeClosure P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero (C (algebraMap g K c))
          rwa [evalAt_C] at this)
        hs c
  have hfrac : ∀ W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ a ∈ A₀, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀
      (constParams α₀ (dv j₀)) adm.evalAt_ne_zero)) →
      (∀ c : g, W (algebraMap g K c) ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero)) →
      ∀ z : K, ∃ a b : K,
      W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b :=
    fun W hWA hWg z => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hgen z
      have hle : ∀ y ∈ Algebra.adjoin g (A₀ : Set K),
          W y ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) := fun y hy => by
        induction hy using Algebra.adjoin_induction with
        | mem y hy => exact hWA y hy
        | algebraMap c => exact hWg c
        | add y z _ _ hy hz => rw [map_add]; exact Subring.add_mem _ hy hz
        | mul y z _ _ hy hz => rw [map_mul]; exact Subring.mul_mem _ hy hz
      exact ⟨a, b, hle a ha, hle b hb, hb0, rfl⟩
  have hWA : ∀ a ∈ A₀, W₀ a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) := fun a ha =>
    memT _ (Finset.mem_union_left _ (Finset.mem_image_of_mem W₀ ha))
  have hWA' : ∀ a ∈ A₀, W₀' a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift (rename Fin.castSucc Ũ) P₀ (constParams α₀ (dv j₀)) adm.evalAt_ne_zero) := fun a ha =>
    memT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem W₀' ha))
  have frac := hfrac W₀ hWA (hground W₀ hW₀ (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_norm_sub_le_of_moveChain hθ sh P₀ W₀ hch) fun b => hWA _ (hsA b))
  have frac' := hfrac W₀' hWA'
    (hground W₀' hW₀'Z (Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_norm_sub_le_of_moveChain hθ (invWord sh) P₀ W₀' hch') fun b => hWA' _ (hsA b))
  let B : LetterSetup.GaussBase k κ v (rename Fin.castSucc Ũ) :=
    { P₀ := P₀, c₀ := constParams α₀ (dv j₀), adm := adm, gauss := hgauss, W₀ := W₀, sg := hsg,
      frac := frac }
  let St : ClassMapData S R sh := ⟨Ũ, B, α₀, dv j₀, rfl, hP₀, hW₀, hP₀g, hW₀g, hgen', hcl⟩
  have sg' : Desingularization.AbsorbingWords.SameGraded P₀ W₀' := fun f hf => hγi (P₀ f) ((map_ne_zero _).2 hf)
  let B' := withEndPoint B W₀' sg' frac'
  have hc₀ : ∀ i, γ (B.c₀ i) = B.c₀ i := fun i => by
    induction i using Fin.lastCases with
    | last => show γ (constParams α₀ (dv j₀) _) = constParams α₀ (dv j₀) _; rw [constParams_last]; exact hγd j₀
    | cast i => show γ (constParams α₀ (dv j₀) _) = constParams α₀ (dv j₀) _; rw [constParams_castSucc]; exact hγα i
  have hγW' : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W₀' = P₀ := AlgHom.ext fun f => γ.apply_symm_apply _
  obtain ⟨hb1, hb2⟩ := pointOf_endPoint_eq_basePoint_of_isometry B W₀' sg' frac' γ hγn hc₀ hγPc hγW'
  refine ⟨St, U₀, rfl, B', A₀, rfl, rfl, ⟨fun a ha => ?_, hgen⟩, fun f hf => ⟨?_, ?_⟩,
    fun Q c h => ⟨fun h' => pointOf_withEndPoint_pointOf B W₀' sg' frac' hb1 h h',
      fun h' => pointOf_withEndPoint_pointOf B' W₀ hsg frac hb2 h h'⟩, ?_, hsA, Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_norm_sub_le_of_moveChain hθ sh P₀ W₀ hch,
    Desingularization.LogResolution.ThickLocalUniformization.MoveChains.ResidueMoves.exists_norm_sub_le_of_moveChain hθ (invWord sh) P₀ W₀' hch'⟩
  · have := hA₀ a ha; rw [hv] at this; exact_mod_cast this
  · exact hallU _ (Finset.mem_union_left _ (Finset.mem_image_of_mem W₀ hf))
  · exact hallU _ (Finset.mem_union_right _ (Finset.mem_image_of_mem W₀' hf))
  · intro f hχ hΦ
    choose χ hχ using hχ
    obtain ⟨e1, e2⟩ := moveChain_mul_wordWeight_eq (OK := IsOverWithResidueIn (v := v) P₀ α₀) (fun Q hQ => hQ.1) hχ hΦ sh P₀ W₀ hP₀ hch
    rw [← wordWeight_true_eq_false_of_isBalancedWord χ α₀ hbal] at e1
    have hW : W₀ f = P₀ f := by
      by_cases f0 : f = 0
      · rw [f0, map_zero, map_zero]
      · exact mul_right_cancel₀ (e2 f0) e1
    refine ⟨hW, ?_⟩
    have h1 : γ (P₀ f) = P₀ f := (hγP f).trans hW
    show γ.symm (P₀ f) = P₀ f
    calc γ.symm (P₀ f) = γ.symm (γ (P₀ f)) := by rw [h1]
      _ = P₀ f := γ.symm_apply_apply _

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains
