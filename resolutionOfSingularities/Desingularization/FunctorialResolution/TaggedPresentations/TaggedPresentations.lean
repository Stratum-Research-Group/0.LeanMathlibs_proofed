import Desingularization.FunctorialResolution.BigCellCharts.BigCellFormalGroupLaw
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open MvPowerSeries

universe u

namespace Desingularization.FunctorialResolution.TaggedPresentations

open Desingularization.SemistableReduction.BallPresentations Desingularization.Functorial.FormalGroupActions Desingularization.FunctorialResolution.BigCellCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

abbrev TaggedPresentation (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Type) : Type u := Σ p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K, (Fin p.N → σ)

def presentations {σ : Type} (ts : List (TaggedPresentation k K σ)) : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) := ts.map Sigma.fst

noncomputable def chartSeries {σ : Type} [Fintype σ] (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) :
    (ts : List (TaggedPresentation k K σ)) → σ → MvPowerSeries (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ k
  | [] => fun _ => 0
  | t :: ts => fun i => subst (Sum.elim (fun j => subst (fun m => X (Sum.inl m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) t.2 j))
      (fun j => subst (fun m => X (Sum.inr m)) (chartSeries μ ts j)) :
        σ ⊕ σ → MvPowerSeries (Fin t.1.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ) k) (μ.mul i)

private theorem chartSeries_cons_eq_mulPair {σ : Type} [Fintype σ] (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ)
    (t : TaggedPresentation k K σ) (ts : List (TaggedPresentation k K σ)) (i : σ) :
    chartSeries μ (t :: ts) i =
      Desingularization.Functorial.FormalGroupActions.mulPair μ
        (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) t.2) (chartSeries μ ts) i := rfl

private theorem constantCoeff_subst_const_zero {σ τ : Type} [Finite σ] (F : MvPowerSeries σ K) :
    constantCoeff (subst (fun _ => (0 : MvPowerSeries τ K)) F) = constantCoeff F := by
  have ha : HasSubst (fun _ : σ => (0 : MvPowerSeries τ K)) :=
    hasSubst_of_constantCoeff_zero fun _ => map_zero _
  rw [constantCoeff_subst ha, finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! hc
      exact hd (Finsupp.ext hc)
    have : constantCoeff (d.prod fun _ e => (0 : MvPowerSeries τ K) ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero (i := i) (by simp [hi]) (by simp [zero_pow hi])
    rw [this, smul_zero]

theorem constantCoeff_chartSeries {σ : Type} [Fintype σ] (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) :
    ∀ (ts : List (TaggedPresentation k K σ)) (i : σ), constantCoeff (chartSeries μ ts i) = 0 := by
  intro ts
  induction ts with
  | nil =>
    intro i
    show constantCoeff (0 : MvPowerSeries _ k) = 0
    exact map_zero _
  | cons t ts ih =>
    intro i
    haveI := (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).fin
    rw [chartSeries_cons_eq_mulPair]
    exact constantCoeff_mulPair μ (constantCoeff_inclusionVar (k := k) t.2) ih i

theorem word_action_eq_subst_chartSeries {σ : Type} [Fintype σ] (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) (A : Desingularization.Functorial.FormalGroupActions.FormalGroupAction μ K) :
    ∀ (ts : List (TaggedPresentation k K σ)), (∀ t ∈ ts, ∀ f, t.1.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction A.coaction t.2 f) →
      ∀ f, (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).τ f = subst (fun i => map (algebraMap k K) (chartSeries μ ts i)) (A.coaction f) := by
  intro ts
  induction ts with
  | nil =>
    intro _ f
    show C f = subst (fun i => map (algebraMap k K) (0 : MvPowerSeries Empty k)) (A.coaction f)
    simp only [map_zero]
    ext d
    obtain rfl : d = 0 := Subsingleton.elim _ _
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_C,
      constantCoeff_subst_const_zero, A.constantCoeff_coaction]
  | cons t ts ih =>
    intro hl f
    haveI := (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).fin
    have h1 : (⇑t.1.τ) = fun c => subst (fun i => map (algebraMap k K)
        (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) t.2 i)) (A.coaction c) :=
      funext fun c => hl t (by simp) c
    have h2 : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).τ =
        fun c => subst (fun i => map (algebraMap k K) (chartSeries μ ts i)) (A.coaction c) :=
      funext (ih fun t' ht' => hl t' (by simp [ht']))
    haveI : Fintype (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ :=
      Fintype.ofFinite _
    show _root_.Desingularization.SemistableReduction.BallPresentations.compExpand (⇑t.1.τ)
      (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).τ f = _
    rw [h1, h2]
    exact doubleCoord_subst_mulPair μ A (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) t.2)
      (chartSeries μ ts) (constantCoeff_inclusionVar (k := k) t.2) (constantCoeff_chartSeries μ ts) f

section

variable {N : ℕ} {L : List (Finset (Fin N × Fin N))}

noncomputable def positions (t : TaggedPresentation k K (Position L)) : Finset (Fin N × Fin N) := Finset.univ.image fun j => (t.2 j).1

noncomputable def positionVariables : (ts : List (TaggedPresentation k K (Position L))) → (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ → MvPowerSeries (Position L) k
  | [] => fun e => Empty.elim e
  | t :: ts => Sum.elim (fun j => X (t.2 j)) (positionVariables ts)

lemma constantCoeff_positionVariables : ∀ (ts : List (TaggedPresentation k K (Position L))) (j : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ), constantCoeff (positionVariables ts j) = 0 := by
  intro ts
  induction ts with
  | nil => intro j; exact Empty.elim j
  | cons t ts ih =>
    intro j
    rcases j with j | j
    · show constantCoeff (X (t.2 j) : MvPowerSeries (Position L) k) = 0
      exact constantCoeff_X _
    · exact ih j

lemma positions_subset_support (t : TaggedPresentation k K (Position L)) : positions t ⊆ support L := by
  intro x hx
  simp only [positions, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨j, rfl⟩ := hx
  exact (t.2 j).2

lemma subst_incl_eq_mask_positions (t : TaggedPresentation k K (Position L)) (j : Position L) :
    subst (fun m => X (t.2 m) : Fin t.1.N → MvPowerSeries (Position L) k) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) t.2 j) =
      mask (positions t) (genericMatrix k (support L) id) j.1.1 j.1.2 := by
  have ha : HasSubst (fun m => X (t.2 m) : Fin t.1.N → MvPowerSeries (Position L) k) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hj : (j : Fin N × Fin N) ∈ support L := j.2
  simp only [mask, genericMatrix, Matrix.of_apply, Prod.mk.eta, dif_pos hj]
  unfold Desingularization.Functorial.FormalGroupActions.inclusionVar
  by_cases h : ∃ m, t.2 m = j
  · rw [dif_pos h, subst_X ha, h.choose_spec, if_pos]
    · rfl
    · exact Finset.mem_image.2 ⟨h.choose, Finset.mem_univ _, by rw [h.choose_spec]⟩
  · rw [dif_neg h, if_neg]
    · rw [← coe_substAlgHom ha, map_zero]
    · intro hm
      simp only [positions, Finset.mem_image, Finset.mem_univ, true_and] at hm
      obtain ⟨m, hm⟩ := hm
      exact h ⟨m, Subtype.ext hm⟩

private theorem subst_positionVariables_cons (t : TaggedPresentation k K (Position L))
    (ts : List (TaggedPresentation k K (Position L)))
    (F : MvPowerSeries (Fin t.1.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ) k) :
    subst (positionVariables (t :: ts)) F =
      subst (Sum.elim (fun j => X (t.2 j)) (positionVariables ts) : Fin t.1.N ⊕
        (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ →
          MvPowerSeries (Position L) k) F := rfl

private theorem entriesOrderAtLeast_genericMatrix_one {τ : Type} (U : Finset (Fin N × Fin N)) (e : U → τ) :
    EntriesOrderAtLeast 1 (genericMatrix k U e) := by
  intro a c
  rw [orderAtLeast_one_iff]
  simp only [genericMatrix, Matrix.of_apply]
  split
  · exact constantCoeff_X _
  · exact map_zero _

theorem subst_positionVariables_chartSeries (hP : IsClosedDisjointFamily L) :
    ∀ (ts : List (TaggedPresentation k K (Position L))) (i : Position L),
      subst (positionVariables ts) (chartSeries (bigCellFormalGroupLaw (k := k) L hP) ts i) =
        iteratedProduct L (genericMatrix k (support L) id) (ts.map positions) i.1.1 i.1.2 := by
  intro ts
  have hG : EntriesOrderAtLeast 1 (genericMatrix k (support L) (id : Position L → Position L)) :=
    entriesOrderAtLeast_genericMatrix_one _ _
  induction ts with
  | nil =>
    intro i
    haveI := (_root_.Desingularization.SemistableReduction.BallPresentations.composeList
      (presentations ([] : List (TaggedPresentation k K (Position L))))).fin
    have ha := hasSubst_of_constantCoeff_zero (constantCoeff_positionVariables (k := k) (K := K) (L := L) [])
    show subst (positionVariables []) (0 : MvPowerSeries _ k) = _
    rw [← coe_substAlgHom ha, map_zero, List.map_nil, iteratedProduct.eq_1, Matrix.zero_apply]
  | cons t ts ih =>
    intro i
    haveI := (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).fin
    set μ := bigCellFormalGroupLaw (k := k) L hP with hμ
    set G := genericMatrix k (support L) (id : Position L → Position L) with hGdef
    set W := iteratedProduct L G ((ts.map positions)) with hW
    set M := mask (positions t) G with hM
    set P' : Fin t.1.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ →
        MvPowerSeries (Position L) k := Sum.elim (fun j => X (t.2 j)) (positionVariables ts) with hP'
    have hP1 : HasSubst P' := by
      apply hasSubst_of_constantCoeff_zero
      rintro (j | j)
      · exact constantCoeff_X _
      · exact constantCoeff_positionVariables ts j
    have hXl : HasSubst (fun m => X (Sum.inl m) : Fin t.1.N →
        MvPowerSeries (Fin t.1.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ) k) :=
      hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
    have hXr : HasSubst (fun m => X (Sum.inr m) :
        (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ →
        MvPowerSeries (Fin t.1.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ) k) :=
      hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
    have hin : HasSubst (Sum.elim
        (fun j => subst (fun m => X (Sum.inl m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) t.2 j))
        (fun j => subst (fun m => X (Sum.inr m)) (chartSeries μ ts j)) : Position L ⊕ Position L →
          MvPowerSeries (Fin t.1.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ) k) := by
      apply hasSubst_of_constantCoeff_zero
      rintro (j | j)
      · exact constantCoeff_subst_eq_zero hXl (fun _ => constantCoeff_X _) (constantCoeff_inclusionVar (k := k) t.2 j)
      · exact constantCoeff_subst_eq_zero hXr (fun _ => constantCoeff_X _) (constantCoeff_chartSeries μ ts j)
    have hWo : EntriesOrderAtLeast 1 W := entriesOrderAtLeast_iteratedProduct L hP hG _
    have hWs : SupportedIn (support L) W := supportedIn_iteratedProduct L hP hG _
    have hMo : EntriesOrderAtLeast 1 M := by
      intro a c
      simp only [hM, mask, Matrix.of_apply]
      split
      · exact hG a c
      · exact orderAtLeast_zero 1
    have hMs : SupportedIn (support L) M := supportedIn_mask (positions_subset_support t) G
    set b : Position L ⊕ Position L → MvPowerSeries (Position L) k :=
      Sum.elim (fun j => M j.1.1 j.1.2) (fun j => W j.1.1 j.1.2) with hb
    have hb0 : ∀ s, constantCoeff (b s) = 0 := by
      rintro (j | j)
      · exact orderAtLeast_one_iff.1 (hMo _ _)
      · exact orderAtLeast_one_iff.1 (hWo _ _)
    have hbs : HasSubst b := hasSubst_of_constantCoeff_zero hb0
    have hfun : (fun s => subst P' ((Sum.elim
        (fun j => subst (fun m => X (Sum.inl m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) t.2 j))
        (fun j => subst (fun m => X (Sum.inr m)) (chartSeries μ ts j)) : Position L ⊕ Position L →
          MvPowerSeries (Fin t.1.N ⊕ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).σ) k) s)) = b := by
      funext s
      rcases s with j | j
      · simp only [Sum.elim_inl, hb]
        rw [subst_comp_subst_apply hXl hP1, hM, ← subst_incl_eq_mask_positions t j]
        congr 1
        funext m
        rw [subst_X hP1]
        rfl
      · simp only [Sum.elim_inr, hb]
        rw [subst_comp_subst_apply hXr hP1, ← ih j]
        congr 1
        funext m
        rw [subst_X hP1]
        rfl
    rw [chartSeries_cons_eq_mulPair, Desingularization.Functorial.FormalGroupActions.mulPair]
    refine (subst_positionVariables_cons t ts _).trans ?_
    rw [← hP', subst_comp_subst_apply hin hP1, hfun, List.map_cons, iteratedProduct.eq_2]
    change subst b (formalLaw L i) = _
    rw [formalLaw.eq_1]
    let φ : MvPowerSeries (Position L ⊕ Position L) k →+* MvPowerSeries (Position L) k :=
      (substAlgHom (R := k) hbs).toRingHom
    have hφ : ∀ f, φ f = subst b f := fun f => by
      simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have hφo : ∀ f, OrderAtLeast 1 f → OrderAtLeast 1 (φ f) := by
      intro f hf
      rw [orderAtLeast_one_iff] at hf ⊢
      rw [hφ]
      exact constantCoeff_subst_eq_zero hbs hb0 hf
    have hmap := map_chartProduct L hP φ hφo (entriesOrderAtLeast_genericMatrix_one (k := k) (support L)
      (Sum.inr : Position L → Position L ⊕ Position L))
      (entriesOrderAtLeast_genericMatrix_one (k := k) (support L) (Sum.inl : Position L → Position L ⊕ Position L))
    have hxW : (genericMatrix k (support L) (Sum.inr : Position L → Position L ⊕ Position L)).map φ = W := by
      ext a c
      simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply]
      split
      · rename_i h
        rw [hφ, subst_X hbs]
        rfl
      · rename_i h
        rw [map_zero, ← hWs]
        simp [mask, h]
    have hyM : (genericMatrix k (support L) (Sum.inl : Position L → Position L ⊕ Position L)).map φ = M := by
      ext a c
      simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply]
      split
      · rename_i h
        rw [hφ, subst_X hbs]
        rfl
      · rename_i h
        rw [map_zero, ← hMs]
        simp [mask, h]
    rw [← hφ, ← Matrix.map_apply (f := ⇑φ), hmap, hxW, hyM]

theorem absorbs_of_bigCell_action (hP : IsClosedDisjointFamily L) (A : Desingularization.Functorial.FormalGroupActions.FormalGroupAction (bigCellFormalGroupLaw (k := k) L hP) K) (ts : List (TaggedPresentation k K (Position L)))
    (hl : ∀ t ∈ ts, ∀ f, t.1.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction A.coaction t.2 f) (hw : (ts.map positions).reverse = L) :
    ∀ p ∈ presentations ts, Desingularization.Functorial.TorusFamilyChains.AbsorbsPresentation (presentations ts) p := by
  intro p hp
  haveI := (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (presentations ts)).fin
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  refine absorbs_of_word (bigCellFormalGroupLaw (k := k) L hP) A (presentations ts) (chartSeries _ ts)
    (positionVariables ts) (constantCoeff_chartSeries _ ts) (constantCoeff_positionVariables ts) ?_
    (word_action_eq_subst_chartSeries _ A ts hl) t.1 t.2 (hl t ht)
  intro i
  rw [subst_positionVariables_chartSeries hP ts i,
    iteratedProduct_eq L hP (entriesOrderAtLeast_genericMatrix_one _ _) (supportedIn_genericMatrix _ _) _ hw]
  have hi : (i : Fin N × Fin N) ∈ support L := i.2
  simp only [genericMatrix, Matrix.of_apply, Prod.mk.eta, dif_pos hi]
  rfl

end

end Desingularization.FunctorialResolution.TaggedPresentations
