import Desingularization.Functorial.BigCellPresentations.BigCellPresentations
import Desingularization.Functorial.StableCharts.StableCharts
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open MvPowerSeries

universe u

namespace Desingularization.Functorial.CoefficientStability

open Desingularization.SemistableReduction.BallPresentations Desingularization.Functorial.FormalGroupActions Desingularization.FunctorialResolution.BigCellCharts Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.VectorExtensionFormalGroup Desingularization.Functorial.TaylorExpansion Desingularization.SemistableReduction.BallFamilies.FlattenSeries
  Desingularization.Functorial.FractionEvaluation Desingularization.FunctorialResolution.TaggedPresentations Desingularization.Functorial.BigCellPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section

theorem coeffIn_subst (S : Submodule k K) {σ τ : Type} [Finite σ] (ψ : σ → MvPowerSeries τ k)
    (hψ : ∀ s, constantCoeff (ψ s) = 0) (F : MvPowerSeries σ K) (hF : _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (S : Set K) F) :
    _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (S : Set K) (subst (fun s => map (algebraMap k K) (ψ s)) F) := by
  intro e
  have hs : HasSubst (fun s => map (algebraMap k K) (ψ s)) := by
    apply hasSubst_of_constantCoeff_zero
    intro s
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hψ, map_zero]
  rw [coeff_subst hs]
  refine finsum_induction (fun x => x ∈ (S : Set K)) S.zero_mem (fun x y hx hy => S.add_mem hx hy) (fun d => ?_)
  have hprod : (d.prod fun s n => (map (algebraMap k K) (ψ s)) ^ n) =
      map (algebraMap k K) (d.prod fun s n => ψ s ^ n) := by
    simp only [Finsupp.prod, map_prod, map_pow]
  rw [hprod, coeff_map, smul_eq_mul, mul_comm, ← Algebra.smul_def]
  exact S.smul_mem _ (hF d)

theorem coeffIn_word (S : Submodule k K) :
    ∀ l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K), (∀ q ∈ l, ∀ g ∈ S, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (S : Set K) (q.τ g)) →
      ∀ g ∈ S, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (S : Set K) ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ g) := by
  intro l
  induction l with
  | nil =>
    intro _ g hg d
    classical
    show coeff d (C g) ∈ (S : Set K)
    rw [coeff_C]
    split_ifs
    · exact hg
    · exact S.zero_mem
  | cons p l ih =>
    intro hl g hg d
    exact hl p List.mem_cons_self _ (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) g hg _) _

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

def liftTag (t : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (CellPosition r)) : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (GroupCoordinate r L) := ⟨t.1, Sum.inl ∘ t.2⟩

variable (hA : IsRationalAction ρ α)

noncomputable def translationTag : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (GroupCoordinate r L) := ⟨_root_.Desingularization.Functorial.BigCellPresentations.translationPart hA, Sum.inr⟩

noncomputable def groupTags : List (_root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (GroupCoordinate r L)) := (_root_.Desingularization.Functorial.BigCellPresentations.torusTag hA :: _root_.Desingularization.Functorial.BigCellPresentations.blockTags hA).map Desingularization.Functorial.CoefficientStability.liftTag ++ [Desingularization.Functorial.CoefficientStability.translationTag hA]

lemma parts_groupTags : _root_.Desingularization.FunctorialResolution.TaggedPresentations.presentations (Desingularization.Functorial.CoefficientStability.groupTags hA) = _root_.Desingularization.Functorial.BigCellPresentations.torusPart hA :: _root_.Desingularization.Functorial.BigCellPresentations.blockParts hA ++ _root_.Desingularization.Functorial.BigCellPresentations.laterParts hA := by
  unfold groupTags presentations blockParts laterParts
  simp only [List.map_append, List.map_cons, List.map_map, List.map_nil, List.cons_append]
  rfl

lemma groupTags_apply : ∀ t ∈ Desingularization.Functorial.CoefficientStability.groupTags hA, ∀ f, t.1.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction t.2 f := by
  intro t ht f
  simp only [groupTags, List.mem_append, List.mem_map, List.mem_singleton] at ht
  rcases ht with ⟨t0, ht0, rfl⟩ | rfl
  · exact (tag_apply hA t0 ht0 f).trans (restrict_restrict _ Sum.inl_injective t0.2 f)
  · exact translationPart_apply_expansion hA f

end

noncomputable def tagCoordinates {σ : Type} : (ts : List (_root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K σ)) → (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (_root_.Desingularization.FunctorialResolution.TaggedPresentations.presentations ts)).σ → MvPowerSeries σ k
  | [] => fun e => Empty.elim e
  | t :: ts => Sum.elim (fun j => X (t.2 j)) (Desingularization.Functorial.CoefficientStability.tagCoordinates ts)

private lemma constantCoeff_inclusionVar_aux {σ τ : Type} (ι : τ → σ) (i : σ) :
    constantCoeff (inclusionVar (k := k) ι i) = 0 := by
  unfold inclusionVar
  split_ifs
  · exact constantCoeff_X _
  · exact map_zero _

private lemma subst_X_comp_aux {σ τ υ : Type} [Finite σ] (f : σ → τ) {a : τ → MvPowerSeries υ k}
    (ha : HasSubst a) (g : MvPowerSeries σ k) :
    subst a (subst (fun m => (X (f m) : MvPowerSeries τ k)) g) = subst (fun m => a (f m)) g := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _) ha]
  congr 1
  funext m
  rw [subst_X ha]

lemma constantCoeff_tagCoordinates {σ : Type} : ∀ (ts : List (_root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K σ)) (j : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (_root_.Desingularization.FunctorialResolution.TaggedPresentations.presentations ts)).σ), constantCoeff (Desingularization.Functorial.CoefficientStability.tagCoordinates ts j) = 0 := by
  intro ts
  induction ts with
  | nil => intro j; exact Empty.elim j
  | cons t ts ih =>
    intro j
    rcases j with j | j
    · exact constantCoeff_X _
    · exact ih j

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma subst_tagCoordinates_cons {σ : Type} [Fintype σ] (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) (t : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K σ) (ts : List (_root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K σ)) (i : σ) :
    subst (Desingularization.Functorial.CoefficientStability.tagCoordinates (t :: ts)) (_root_.Desingularization.FunctorialResolution.TaggedPresentations.chartSeries μ (t :: ts) i) =
      subst (Sum.elim (fun j => subst (fun m => (X (t.2 m) : MvPowerSeries σ k)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) t.2 j))
        (fun j => subst (Desingularization.Functorial.CoefficientStability.tagCoordinates ts) (_root_.Desingularization.FunctorialResolution.TaggedPresentations.chartSeries μ ts j))) (μ.mul i) := by
  haveI : ∀ l : List (LocalPresentation k K), Finite (composeList l).σ := fun l => (composeList l).fin
  have ha : HasSubst (tagCoordinates (t :: ts)) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_tagCoordinates (t :: ts))
  simp only [chartSeries.eq_2]
  refine (subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ?hc) ha _).trans ?main
  case main =>
    congr 1
    funext v
    rcases v with j | j
    · exact subst_X_comp_aux Sum.inl ha _
    · exact subst_X_comp_aux Sum.inr ha _
  case hc =>
    intro v
    rcases v with j | j
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)
        (fun _ => constantCoeff_X _) (constantCoeff_inclusionVar_aux _ _)
    · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)
        (fun _ => constantCoeff_X _) (constantCoeff_chartSeries μ ts j)

lemma liftTag_mask (t : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (CellPosition r)) (j : GroupCoordinate r L) :
    subst (fun m => (X ((Desingularization.Functorial.CoefficientStability.liftTag (L := L) t).2 m) : MvPowerSeries (GroupCoordinate r L) k)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Desingularization.Functorial.CoefficientStability.liftTag (L := L) t).2 j) =
      Sum.elim (fun q : CellPosition r => mask (_root_.Desingularization.FunctorialResolution.TaggedPresentations.positions t) (genericMatrix k (support (cellLetters r)) (Sum.inl : CellPosition r → GroupCoordinate r L)) q.1.1 q.1.2)
        (fun _ => 0) j := by
  rcases j with q | l
  · have hX : HasSubst (fun x : CellPosition r => (X (Sum.inl x) : MvPowerSeries (GroupCoordinate r L) k)) :=
      hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
    have h1 : inclusionVar (k := k) (liftTag (L := L) t).2 (Sum.inl q) = inclusionVar t.2 q :=
      incl_comp Sum.inl_injective t.2 q
    have h2 := subst_X_comp_aux (k := k) t.2 hX (inclusionVar t.2 q)
    rw [h1]
    refine h2.symm.trans ?_
    rw [subst_incl_eq_mask_positions t q]
    simp only [mask, genericMatrix, Matrix.of_apply, Sum.elim_inl]
    split_ifs <;> simp [subst_X hX, subst_zero_of_hasSubst hX]
  · rw [incl_of_not_mem_range (k := k) (ι := (liftTag (L := L) t).2) (i := Sum.inr l)
      (fun j h => Sum.inl_ne_inr h)]
    exact subst_zero_of_hasSubst (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)

lemma translationTag_mask (hA : IsRationalAction ρ α) (j : GroupCoordinate r L) :
    subst (fun m => (X ((Desingularization.Functorial.CoefficientStability.translationTag hA).2 m) : MvPowerSeries (GroupCoordinate r L) k)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Desingularization.Functorial.CoefficientStability.translationTag hA).2 j) =
      Sum.elim (fun _ => 0) (fun l => X (Sum.inr l)) j := by
  rcases j with q | l
  · rw [incl_of_not_mem_range (k := k) (ι := (translationTag hA).2) (i := Sum.inl q)
      (fun j h => Sum.inr_ne_inl h)]
    exact subst_zero_of_hasSubst (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)
  · have hinj : Function.Injective (translationTag hA).2 := Sum.inr_injective
    have h := incl_self (k := k) hinj (l : Fin (translationTag hA).1.N)
    change subst _ (inclusionVar (translationTag hA).2 ((translationTag hA).2 l)) = _
    rw [h]
    exact subst_X (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _) _

lemma letterMatrix_entries {τ : Type} (M : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries τ k))
    (hM : SupportedIn (support (cellLetters r)) M) : positionMatrix k r (fun q => M q.1.1 q.1.2) = M := by
  ext a b
  have h : mask (support (cellLetters r)) M = M := hM
  have h' := congrFun (congrFun h a) b
  simp only [positionMatrix, mask, Matrix.of_apply] at h' ⊢
  split_ifs at h' ⊢ with h1
  · rfl
  · rw [← h']

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma constantCoeff_elim {σ : Type} [Fintype σ] (μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ) (t : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K σ) (ts : List (_root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K σ)) :
    ∀ v, constantCoeff ((Sum.elim (fun j => subst (fun m => (X (t.2 m) : MvPowerSeries σ k)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) t.2 j))
      (fun j => subst (Desingularization.Functorial.CoefficientStability.tagCoordinates ts) (_root_.Desingularization.FunctorialResolution.TaggedPresentations.chartSeries μ ts j)) : σ ⊕ σ → MvPowerSeries σ k) v) = 0 := by
  intro v
  haveI : ∀ l : List (LocalPresentation k K), Finite (composeList l).σ := fun l => (composeList l).fin
  rcases v with j | j
  · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)
      (fun _ => constantCoeff_X _) (constantCoeff_inclusionVar_aux _ _)
  · exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (constantCoeff_tagCoordinates ts))
      (constantCoeff_tagCoordinates ts) (constantCoeff_chartSeries μ ts j)

private lemma subst_cell_entry_aux (ρ : LinearRepresentationData k r L) {τ : Type}
    {b : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries τ k}
    (hb : ∀ v, constantCoeff (b v) = 0) (p : CellPosition r) :
    subst b ((formalGroupLaw k r L ρ).mul (Sum.inl p)) =
      chartProduct (cellLetters r) (positionMatrix k r (fun q => b (.inr (.inl q))))
        (positionMatrix k r (fun q => b (.inl (.inl q)))) p.1.1 p.1.2 := by
  rw [show (formalGroupLaw k r L ρ).mul (Sum.inl p) = groupLaw ρ (Sum.inl p) from rfl,
    subst_groupLaw_cell ρ hb p,
    ← letterMatrix_apply (fun p => subst (Sum.elim (fun q => b (.inl (.inl q))) (fun q => b (.inr (.inl q))))
      (formalLaw (k := k) (cellLetters r) p)) p,
    positionMatrix_formalLaw (fun q => hb _) (fun q => hb _)]

private lemma subst_translation_entry_aux (ρ : LinearRepresentationData k r L) {τ : Type}
    {b : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries τ k}
    (hb : ∀ v, constantCoeff (b v) = 0) (l : Fin L) :
    subst b ((formalGroupLaw k r L ρ).mul (Sum.inr l)) =
      b (.inr (.inr l)) + ∑ m, subst (fun q => b (.inr (.inl q))) (representationSeries k r L ρ l m) * b (.inl (.inr m)) :=
  subst_groupLaw_translation ρ hb l

private lemma positionMatrix_zero_aux {τ : Type} :
    positionMatrix k r (fun _ => (0 : MvPowerSeries τ k)) = 0 := by
  ext i j n
  simp [positionMatrix]

theorem subst_tagCoordinates_chart (hA : IsRationalAction ρ α) : ∀ (hts : List (_root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (CellPosition r))) (i : GroupCoordinate r L),
    subst (Desingularization.Functorial.CoefficientStability.tagCoordinates (hts.map (Desingularization.Functorial.CoefficientStability.liftTag (L := L)) ++ [Desingularization.Functorial.CoefficientStability.translationTag hA])) (_root_.Desingularization.FunctorialResolution.TaggedPresentations.chartSeries (formalGroupLaw k r L ρ) (hts.map Desingularization.Functorial.CoefficientStability.liftTag ++ [Desingularization.Functorial.CoefficientStability.translationTag hA]) i) =
      Sum.elim (fun p : CellPosition r => iteratedProduct (cellLetters r) (genericMatrix k (support (cellLetters r)) (Sum.inl : CellPosition r → GroupCoordinate r L)) (hts.map _root_.Desingularization.FunctorialResolution.TaggedPresentations.positions) p.1.1 p.1.2)
        (fun l => X (Sum.inr l)) i := by
  haveI : ∀ l : List (LocalPresentation k K), Finite (composeList l).σ := fun l => (composeList l).fin
  have hC := isClosedDisjointFamily_cellLetters r
  have hG := entriesOrderAtLeast_one_genericMatrix (k := k) (support (cellLetters r))
    (Sum.inl : CellPosition r → GroupCoordinate r L)
  intro hts
  induction hts with
  | nil =>
    intro i
    have hb := constantCoeff_elim (formalGroupLaw k r L ρ) (translationTag hA) []
    have h0 : HasSubst (tagCoordinates (k := k) (K := K) (σ := GroupCoordinate r L) []) :=
      hasSubst_of_constantCoeff_zero (constantCoeff_tagCoordinates [])
    refine (subst_tagCoordinates_cons (formalGroupLaw k r L ρ) (translationTag hA) [] i).trans ?_
    rcases i with p | l
    · rw [subst_cell_entry_aux ρ hb p]
      simp only [Sum.elim_inl, Sum.elim_inr, translationTag_mask hA, chartSeries.eq_1,
        subst_zero_of_hasSubst h0, positionMatrix_zero_aux, List.map_nil, iteratedProduct.eq_1]
      rw [chartProduct_zero_left _ hC (entriesOrderAtLeast_zero 1) (supportedIn_zero _)]
    · rw [subst_translation_entry_aux ρ hb l]
      simp only [Sum.elim_inl, Sum.elim_inr, translationTag_mask hA, chartSeries.eq_1,
        subst_zero_of_hasSubst h0, representationSeries_at_zero, zero_add, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
  | cons h hts ih =>
    intro i
    have hb := constantCoeff_elim (formalGroupLaw k r L ρ) (liftTag h)
      (hts.map (liftTag (L := L)) ++ [translationTag hA])
    refine (subst_tagCoordinates_cons (formalGroupLaw k r L ρ) (liftTag h)
      (hts.map (liftTag (L := L)) ++ [translationTag hA]) i).trans ?_
    rcases i with p | l
    · rw [subst_cell_entry_aux ρ hb p]
      simp only [Sum.elim_inl, Sum.elim_inr, liftTag_mask, ih]
      rw [letterMatrix_entries _ (supportedIn_iteratedProduct _ hC hG _),
        letterMatrix_entries _ (supportedIn_mask (positions_subset_support h) _)]
      simp only [List.map_cons, iteratedProduct.eq_2]
    · rw [subst_translation_entry_aux ρ hb l]
      simp only [Sum.elim_inl, Sum.elim_inr, liftTag_mask, ih, mul_zero, Finset.sum_const_zero, add_zero]

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hA : IsRationalAction ρ α)

lemma groupTags_inverse (i : GroupCoordinate r L) : subst (Desingularization.Functorial.CoefficientStability.tagCoordinates (Desingularization.Functorial.CoefficientStability.groupTags hA)) (_root_.Desingularization.FunctorialResolution.TaggedPresentations.chartSeries (formalGroupLaw k r L ρ) (Desingularization.Functorial.CoefficientStability.groupTags hA) i) = X i := by
  have hG := entriesOrderAtLeast_one_genericMatrix (k := k) (support (cellLetters r))
    (Sum.inl : CellPosition r → GroupCoordinate r L)
  refine (subst_tagCoordinates_chart hA (torusTag hA :: blockTags hA) i).trans ?_
  rw [map_letter_tags hA, iteratedProduct_eq _ (isClosedDisjointFamily_cellLetters r) hG
    (supportedIn_genericMatrix _ _) _ rfl]
  rcases i with p | l
  · simp [genericMatrix]
  · rfl

theorem expansion_eq_word (g : K) :
    (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction g = subst (fun j => map (algebraMap k K) (Desingularization.Functorial.CoefficientStability.tagCoordinates (Desingularization.Functorial.CoefficientStability.groupTags hA) j)) ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList (_root_.Desingularization.FunctorialResolution.TaggedPresentations.presentations (Desingularization.Functorial.CoefficientStability.groupTags hA))).τ g) := by
  haveI : ∀ l : List (LocalPresentation k K), Finite (composeList l).σ := fun l => (composeList l).fin
  have h1 : HasSubst (chartSeries (formalGroupLaw k r L ρ) (groupTags hA)) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_chartSeries _ _)
  have h2 : HasSubst (tagCoordinates (groupTags hA)) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_tagCoordinates _)
  rw [word_action_eq_subst_chartSeries _ (formalAction k K r L hA) _ (groupTags_apply hA) g,
    subst_comp_subst_apply (h1.map _) (h2.map _)]
  have hfam : (fun i => subst (fun j => map (algebraMap k K) (tagCoordinates (groupTags hA) j))
      (map (algebraMap k K) (chartSeries (formalGroupLaw k r L ρ) (groupTags hA) i))) = fun i => X i := by
    funext i
    rw [← map_subst h2, groupTags_inverse hA i, map_X]
  rw [hfam, subst_self]
  rfl

theorem coeffIn_expansion (S : Submodule k K)
    (hS : ∀ q ∈ _root_.Desingularization.Functorial.BigCellPresentations.torusPart hA :: _root_.Desingularization.Functorial.BigCellPresentations.blockParts hA ++ _root_.Desingularization.Functorial.BigCellPresentations.laterParts hA, ∀ g ∈ S, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (S : Set K) (q.τ g)) :
    ∀ g ∈ S, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (S : Set K) ((Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction g) := by
  haveI : ∀ l : List (LocalPresentation k K), Finite (composeList l).σ := fun l => (composeList l).fin
  intro g hg
  rw [expansion_eq_word hA g]
  refine coeffIn_subst S _ (constantCoeff_tagCoordinates _) _ ?_
  refine coeffIn_word S _ ?_ g hg
  rw [parts_groupTags hA]
  exact hS

end

section

variable {r L : ℕ}

variable (k r L) in
noncomputable def coordinateEntry (a b : Fin (r + 2)) : MvPowerSeries (Coordinate r L) k :=
  if h : a.val < r ∧ b.val < r then X (Coordinate.linear ⟨a.val, h.1⟩ ⟨b.val, h.2⟩)
  else if a = b ∧ a.val = r then X Coordinate.firstTorus
  else if a = b ∧ a.val = r + 1 then X Coordinate.secondTorus else 0

variable (k r L) in
noncomputable def coordinateMatrix : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries (Coordinate r L) k) := Matrix.of (Desingularization.Functorial.CoefficientStability.coordinateEntry k r L)

lemma order_coordinateMatrix : EntriesOrderAtLeast 1 (Desingularization.Functorial.CoefficientStability.coordinateMatrix k r L) := by
  intro a b
  rw [orderAtLeast_one_iff]
  simp only [coordinateMatrix, coordinateEntry, Matrix.of_apply]
  split_ifs <;> simp

lemma carried_coordinateMatrix : SupportedIn (support (cellLetters r)) (Desingularization.Functorial.CoefficientStability.coordinateMatrix k r L) := by
  show mask _ _ = _
  refine Matrix.ext fun a b => ?_
  simp only [mask, Matrix.of_apply, coordinateMatrix]
  split_ifs with h
  · rfl
  · have h' := (mem_support_cellLetters r a b).not.mp h
    push Not at h'
    unfold coordinateEntry
    split_ifs with h1 h2 h3
    · exact absurd h1.2 (not_lt.mpr (h'.2 h1.1))
    · exact absurd h2.1 h'.1
    · exact absurd h3.1 h'.1
    · rfl

lemma exists_chartPreimage : ∃ b : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries (Coordinate r L) k),
    (EntriesOrderAtLeast 1 b ∧ SupportedIn (support (cellLetters r)) b) ∧ cellChart (cellLetters r) b = 1 + Desingularization.Functorial.CoefficientStability.coordinateMatrix k r L := by
  obtain ⟨b, hb, -⟩ := existsUnique_cellChart_eq (cellLetters r) (isClosedDisjointFamily_cellLetters r)
    (1 + coordinateMatrix k r L) (by rw [add_sub_cancel_left]; exact order_coordinateMatrix)
    (by rw [add_sub_cancel_left]; exact carried_coordinateMatrix)
  exact ⟨b, hb⟩

variable (k r L) in
noncomputable def chartPreimage : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries (Coordinate r L) k) :=
  Classical.choose (Desingularization.Functorial.CoefficientStability.exists_chartPreimage (k := k) (r := r) (L := L))

lemma chartPreimage_spec : (EntriesOrderAtLeast 1 (Desingularization.Functorial.CoefficientStability.chartPreimage k r L) ∧ SupportedIn (support (cellLetters r)) (Desingularization.Functorial.CoefficientStability.chartPreimage k r L)) ∧ cellChart (cellLetters r) (Desingularization.Functorial.CoefficientStability.chartPreimage k r L) = 1 + Desingularization.Functorial.CoefficientStability.coordinateMatrix k r L := by
  exact Classical.choose_spec (exists_chartPreimage (k := k) (r := r) (L := L))

variable (k r L) in
noncomputable def inverseCoordinates : GroupCoordinate r L → MvPowerSeries (Coordinate r L) k :=
  Sum.elim (fun p : CellPosition r => Desingularization.Functorial.CoefficientStability.chartPreimage k r L p.1.1 p.1.2) (fun l => X (Coordinate.translation l))

lemma constantCoeff_inverseCoordinates (s : GroupCoordinate r L) : constantCoeff (Desingularization.Functorial.CoefficientStability.inverseCoordinates k r L s) = 0 := by
  rcases s with p | l
  · exact (orderAtLeast_one_iff).mp (chartPreimage_spec.1.1 p.1.1 p.1.2)
  · exact constantCoeff_X _

lemma subst_inverseCoordinates (x : Coordinate r L) : subst (Desingularization.Functorial.CoefficientStability.inverseCoordinates k r L) (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L x) = X x + C (identityValue x) := by
  have hw := constantCoeff_inverseCoordinates (k := k) (r := r) (L := L)
  have hpm : positionMatrix k r (fun q => inverseCoordinates k r L (Sum.inl q)) = chartPreimage k r L :=
    letterMatrix_entries _ chartPreimage_spec.1.2
  cases x with
  | translation l =>
    rw [groundCoordinateSeries_subst_translation hw l]
    simp [inverseCoordinates, identityValue]
  | linear a b =>
    rw [groundCoordinateSeries_subst_entry hw _ (fun l h => by cases h), hpm, chartPreimage_spec.2]
    simp [matrixCoordinates, coordinateMatrix, coordinateEntry, identityValue, Matrix.one_apply]
    exact add_comm _ _
  | firstTorus =>
    rw [groundCoordinateSeries_subst_entry hw _ (fun l h => by cases h), hpm, chartPreimage_spec.2]
    simp [matrixCoordinates, coordinateMatrix, coordinateEntry, identityValue, Matrix.one_apply]
    exact add_comm _ _
  | secondTorus =>
    rw [groundCoordinateSeries_subst_entry hw _ (fun l h => by cases h), hpm, chartPreimage_spec.2]
    simp [matrixCoordinates, coordinateMatrix, coordinateEntry, identityValue, Matrix.one_apply]
    exact add_comm _ _

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma algebraMap_identityCoordinate (x : Coordinate r L) : algebraMap k K (identityValue x) = identityValue x := by
  cases x <;> simp [identityValue]

lemma constantCoeff_coordinateSeries_sub (x : Coordinate r L) : constantCoeff (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x - C (identityValue x)) = 0 := by
  rw [map_sub, constantCoeff_coordinateSeries, constantCoeff_C, sub_self]

lemma subst_identityExpansion (P : MvPolynomial (Coordinate r L) K) :
    subst (fun x => Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x - C (identityValue x)) (Desingularization.Functorial.StableCharts.identityExpansion r L K P) = Desingularization.Functorial.TaylorExpansion.localExpansion k K r L P := by
  have hb : HasSubst (fun x => coordinateSeries k K r L x - C (identityValue x)) :=
    hasSubst_of_constantCoeff_zero constantCoeff_coordinateSeries_sub
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [Desingularization.Functorial.StableCharts.identityExpansion,
      Desingularization.Functorial.StableCharts.translateToIdentity, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.coe_C, subst_C, localExpansion, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C]
  | add p q hp hq =>
    simp only [Desingularization.Functorial.StableCharts.identityExpansion, map_add, MvPolynomial.coe_add,
      subst_add hb] at hp hq ⊢
    rw [hp, hq]
  | mul_X p x hp =>
    simp only [Desingularization.Functorial.StableCharts.identityExpansion, map_mul, MvPolynomial.coe_mul,
      subst_mul hb] at hp ⊢
    rw [hp]
    congr 1
    simp only [Desingularization.Functorial.StableCharts.translateToIdentity, MvPolynomial.aeval_X,
      MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_C, subst_add hb, subst_X hb, subst_C,
      localExpansion, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, sub_add_cancel]

theorem expansion_eq_subst (hA : IsRationalAction ρ α) (Φy : K → MvPowerSeries (Coordinate r L) K)
    (hΦ : ∀ (g : K) (P Q : MvPolynomial (Coordinate r L) K), MvPolynomial.eval identityValue Q ≠ 0 →
      α g * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P →
      Φy g * Desingularization.Functorial.StableCharts.identityExpansion r L K Q = Desingularization.Functorial.StableCharts.identityExpansion r L K P) (g : K) :
    (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction g = subst (fun x => Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x - C (identityValue x)) (Φy g) := by
  have hb : HasSubst (fun x => coordinateSeries k K r L x - C (identityValue x)) :=
    hasSubst_of_constantCoeff_zero constantCoeff_coordinateSeries_sub
  obtain ⟨P, Q, hQ, hPQ, -⟩ := hA.identity g
  have hunit : IsUnit (localExpansion k K r L Q) := isUnit_localExpansion hQ
  have hadm : IsAdmissibleFraction (localExpansion k K r L) (α g) P Q := by
    unfold IsAdmissibleFraction
    exact ⟨hunit, hPQ⟩
  change expansion k K r L hA g = _
  rw [expansion_apply, evalFraction_eq _ hadm]
  symm
  apply eq_mul_ring_inverse hunit
  have h := congrArg (subst (fun x => coordinateSeries k K r L x - C (identityValue x))) (hΦ g P Q hQ hPQ)
  rw [subst_mul hb, subst_identityExpansion, subst_identityExpansion] at h
  exact h

theorem expansion_eq_of_taylor (hA : IsRationalAction ρ α) (Φy : K → MvPowerSeries (Coordinate r L) K)
    (hΦ : ∀ (g : K) (P Q : MvPolynomial (Coordinate r L) K), MvPolynomial.eval identityValue Q ≠ 0 →
      α g * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P →
      Φy g * Desingularization.Functorial.StableCharts.identityExpansion r L K Q = Desingularization.Functorial.StableCharts.identityExpansion r L K P) (g : K) :
    Φy g = subst (fun s => map (algebraMap k K) (Desingularization.Functorial.CoefficientStability.inverseCoordinates k r L s)) ((Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction g) := by
  have hb : HasSubst (fun x => coordinateSeries k K r L x - C (identityValue x)) :=
    hasSubst_of_constantCoeff_zero constantCoeff_coordinateSeries_sub
  have hi : HasSubst (fun s => map (algebraMap k K) (inverseCoordinates k r L s)) :=
    (hasSubst_of_constantCoeff_zero constantCoeff_inverseCoordinates).map _
  rw [expansion_eq_subst hA Φy hΦ g, subst_comp_subst_apply hb hi]
  have hfam : (fun x => subst (fun s => map (algebraMap k K) (inverseCoordinates k r L s))
      (coordinateSeries k K r L x - C (identityValue x))) = fun x => X x := by
    funext x
    rw [subst_sub hi, coordinateSeries_subst constantCoeff_inverseCoordinates, subst_inverseCoordinates,
      subst_C, map_add, map_X, map_C, algebraMap_identityCoordinate, add_sub_cancel_right]
  rw [hfam, subst_self]
  rfl

theorem coefficients_transfer (hA : IsRationalAction ρ α) (S : Submodule k K)
    (hS : ∀ q ∈ _root_.Desingularization.Functorial.BigCellPresentations.torusPart hA :: _root_.Desingularization.Functorial.BigCellPresentations.blockParts hA ++ _root_.Desingularization.Functorial.BigCellPresentations.laterParts hA, ∀ g ∈ S, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (S : Set K) (q.τ g))
    (Φy : K → MvPowerSeries (Coordinate r L) K)
    (hΦ : ∀ (g : K) (P Q : MvPolynomial (Coordinate r L) K), MvPolynomial.eval identityValue Q ≠ 0 →
      α g * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P →
      Φy g * Desingularization.Functorial.StableCharts.identityExpansion r L K Q = Desingularization.Functorial.StableCharts.identityExpansion r L K P) :
    ∀ g ∈ S, ∀ m, coeff m (Φy g) ∈ S := by
  intro g hg m
  rw [expansion_eq_of_taylor hA Φy hΦ g]
  exact coeffIn_subst S _ constantCoeff_inverseCoordinates _ (coeffIn_expansion hA S hS g hg) m

theorem coefficients_transfer_set (hA : IsRationalAction ρ α) (J : Set K) (h0 : (0 : K) ∈ J)
    (hadd : ∀ a b, a ∈ J → b ∈ J → a + b ∈ J) (hsmul : ∀ (c : k) a, a ∈ J → algebraMap k K c * a ∈ J)
    (hS : ∀ q ∈ _root_.Desingularization.Functorial.BigCellPresentations.torusPart hA :: _root_.Desingularization.Functorial.BigCellPresentations.blockParts hA ++ _root_.Desingularization.Functorial.BigCellPresentations.laterParts hA, ∀ g ∈ J, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn J (q.τ g))
    (Φy : K → MvPowerSeries (Coordinate r L) K)
    (hΦ : ∀ (g : K) (P Q : MvPolynomial (Coordinate r L) K), MvPolynomial.eval identityValue Q ≠ 0 →
      α g * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P →
      Φy g * Desingularization.Functorial.StableCharts.identityExpansion r L K Q = Desingularization.Functorial.StableCharts.identityExpansion r L K P) :
    ∀ g ∈ J, ∀ m, coeff m (Φy g) ∈ J := by
  let S : Submodule k K :=
    { carrier := J
      add_mem' := fun {a b} ha hb => hadd a b ha hb
      zero_mem' := h0
      smul_mem' := fun c a ha => by rw [Algebra.smul_def]; exact hsmul c a ha }
  exact coefficients_transfer hA S hS Φy hΦ

end

end Desingularization.Functorial.CoefficientStability
