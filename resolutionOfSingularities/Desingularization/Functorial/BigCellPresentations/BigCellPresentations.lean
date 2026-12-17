import Desingularization.Functorial.TaylorExpansion.TaylorExpansion
import Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentations
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open MvPowerSeries

universe u

namespace Desingularization.Functorial.BigCellPresentations

open Desingularization.SemistableReduction.BallPresentations Desingularization.Functorial.FormalGroupActions Desingularization.FunctorialResolution.BigCellCharts Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.VectorExtensionFormalGroup Desingularization.Functorial.TaylorExpansion Desingularization.SemistableReduction.BallFamilies.FlattenSeries
  Desingularization.Functorial.FractionEvaluation Desingularization.FunctorialResolution.TaggedPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section

lemma incl_self {σ τ : Type} {ι : τ → σ} (hι : Function.Injective ι) (j : τ) : Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι (ι j) = X j := by
  have h : ∃ j', ι j' = ι j := ⟨j, rfl⟩
  unfold Desingularization.Functorial.FormalGroupActions.inclusionVar
  rw [dif_pos h, hι h.choose_spec]

lemma incl_of_not_mem_range {σ τ : Type} {ι : τ → σ} {i : σ} (h : ∀ j, ι j ≠ i) : Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i = 0 := by
  unfold Desingularization.Functorial.FormalGroupActions.inclusionVar
  rw [dif_neg (fun ⟨j, hj⟩ => h j hj)]

lemma incl_comp {σ τ ρ : Type} {ι1 : τ → σ} (h1 : Function.Injective ι1) (ι2 : ρ → τ) (j : τ) :
    Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (ι1 ∘ ι2) (ι1 j) = Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι2 j := by
  have hP : (fun j'' => (ι1 ∘ ι2) j'' = ι1 j) = (fun j'' => ι2 j'' = j) := funext fun _ => propext h1.eq_iff
  have key : ∀ (P Q : ρ → Prop) (_ : P = Q) (e1 : ∃ x, P x) (e2 : ∃ x, Q x), e1.choose = e2.choose := by
    intro P Q hPQ e1 e2; subst hPQ; rfl
  unfold Desingularization.Functorial.FormalGroupActions.inclusionVar
  by_cases h : ∃ j', ι2 j' = j
  · have h' : ∃ j', (ι1 ∘ ι2) j' = ι1 j := let ⟨j', hj'⟩ := h; ⟨j', by simp [hj']⟩
    rw [dif_pos h', dif_pos h, key _ _ hP h' h]
  · have h' : ¬ ∃ j', (ι1 ∘ ι2) j' = ι1 j := fun ⟨j', hj'⟩ => h ⟨j', h1 hj'⟩
    rw [dif_neg h', dif_neg h]

end

section

variable {σ : Type} [Fintype σ]

noncomputable def restrictHom (Φ : K →ₐ[k] MvPowerSeries σ K) {τ : Type} (ι : τ → σ) : K →ₐ[k] MvPowerSeries τ K :=
  (Desingularization.Functorial.FormalGroupActions.substAlg (k := k) (hasSubst_of_constantCoeff_zero (fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar (k := k) ι i)))).comp Φ

lemma restrictHom_apply (Φ : K →ₐ[k] MvPowerSeries σ K) {τ : Type} (ι : τ → σ) (f : K) :
    Desingularization.Functorial.BigCellPresentations.restrictHom Φ ι f = Desingularization.Functorial.FormalGroupActions.restrictCoaction Φ ι f := by
  rw [Desingularization.Functorial.BigCellPresentations.restrictHom, AlgHom.comp_apply, Desingularization.Functorial.FormalGroupActions.substAlg_apply]; rfl

lemma constantCoeff_restrict (Φ : K →ₐ[k] MvPowerSeries σ K) {τ : Type} (ι : τ → σ) (f : K) :
    constantCoeff (Desingularization.Functorial.FormalGroupActions.restrictCoaction Φ ι f) = constantCoeff (Φ f) :=
  constantCoeff_subst_of_constantCoeff_eq_zero (fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar (k := k) ι i)) _

lemma restrict_restrict (Φ : K →ₐ[k] MvPowerSeries σ K) {τ : Type} [Fintype τ] {ι1 : τ → σ}
    (h1 : Function.Injective ι1) {ρ : Type} (ι2 : ρ → τ) (f : K) :
    Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.BigCellPresentations.restrictHom Φ ι1) ι2 f = Desingularization.Functorial.FormalGroupActions.restrictCoaction Φ (ι1 ∘ ι2) f := by
  have ha : ∀ i, constantCoeff (map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι1 i)) = 0 := fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι1 i)
  have hb : ∀ i, constantCoeff (map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι2 i) : MvPowerSeries ρ K) = 0 :=
    fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι2 i)
  unfold Desingularization.Functorial.FormalGroupActions.restrictCoaction
  rw [Desingularization.Functorial.BigCellPresentations.restrictHom_apply, Desingularization.Functorial.FormalGroupActions.restrictCoaction, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha)
    (hasSubst_of_constantCoeff_zero hb)]
  congr 1
  funext i
  by_cases hi : ∃ j, ι1 j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [Desingularization.Functorial.BigCellPresentations.incl_self h1, Desingularization.Functorial.BigCellPresentations.incl_comp h1, map_X, subst_X (hasSubst_of_constantCoeff_zero hb)]
  · have h0 : Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι1 i = 0 := Desingularization.Functorial.BigCellPresentations.incl_of_not_mem_range (fun j hj => hi ⟨j, hj⟩)
    have h0' : Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (ι1 ∘ ι2) i = 0 := Desingularization.Functorial.BigCellPresentations.incl_of_not_mem_range (fun j hj => hi ⟨ι2 j, hj⟩)
    rw [h0, h0', map_zero, map_zero, subst_zero_of_hasSubst (hasSubst_of_constantCoeff_zero hb)]

noncomputable def restrictedPresentation (Φ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (Φ f) = f) {N : ℕ}
    (ι : Fin N → σ) (c : k) (ε : Fin N → Bool) : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K where
  N := N
  τ := Desingularization.Functorial.BigCellPresentations.restrictHom Φ ι
  id0 f := by rw [Desingularization.Functorial.BigCellPresentations.restrictHom_apply, Desingularization.Functorial.BigCellPresentations.constantCoeff_restrict, h0]
  T := algebraMap k K c
  ε := ε
  expand_radius := by rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]

lemma restrictedPresentation_apply (Φ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (Φ f) = f) {N : ℕ}
    (ι : Fin N → σ) (c : k) (ε : Fin N → Bool) (f : K) : (Desingularization.Functorial.BigCellPresentations.restrictedPresentation Φ h0 ι c ε).τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction Φ ι f :=
  Desingularization.Functorial.BigCellPresentations.restrictHom_apply Φ ι f

noncomputable def subAction {μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ} (A : Desingularization.Functorial.FormalGroupActions.FormalGroupAction μ K) {τ : Type} [Fintype τ] (μ' : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k τ) (ι : τ → σ)
    (h : ∀ i, Desingularization.Functorial.FormalGroupActions.mulPair μ (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) i = subst μ'.mul (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i)) : Desingularization.Functorial.FormalGroupActions.FormalGroupAction μ' K where
  coaction := Desingularization.Functorial.BigCellPresentations.restrictHom A.coaction ι
  constantCoeff_coaction f := by rw [Desingularization.Functorial.BigCellPresentations.restrictHom_apply, Desingularization.Functorial.BigCellPresentations.constantCoeff_restrict, A.constantCoeff_coaction]
  coaction_comp f := by
    have e : ∀ c, Desingularization.Functorial.BigCellPresentations.restrictHom A.coaction ι c = subst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i)) (A.coaction c) :=
      fun c => Desingularization.Functorial.BigCellPresentations.restrictHom_apply A.coaction ι c
    have e' : (⇑(Desingularization.Functorial.BigCellPresentations.restrictHom A.coaction ι) : K → MvPowerSeries τ K) =
        fun c => subst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i)) (A.coaction c) := funext e
    have ha : ∀ i, constantCoeff (map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i)) = 0 := fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι i)
    have hm : ∀ i, constantCoeff (map (algebraMap k K) (μ'.mul i)) = 0 := fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (μ'.constantCoeff_mul i)
    rw [e', Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_mulPair μ A _ _ (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι) (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι)]
    beta_reduce
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) (hasSubst_of_constantCoeff_zero hm)]
    congr 1; funext i
    rw [h i, map_subst (hasSubst_of_constantCoeff_zero μ'.constantCoeff_mul)]

theorem group_of_law {μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ} (A : Desingularization.Functorial.FormalGroupActions.FormalGroupAction μ K) {N : ℕ} (ι : Fin N → σ)
    (law : Fin N → MvPowerSeries (Fin N ⊕ Fin N) k) (hlaw : ∀ j, constantCoeff (law j) = 0)
    (h : ∀ i, Desingularization.Functorial.FormalGroupActions.mulPair μ (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) i = subst law (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i))
    (law' : Fin N → MvPowerSeries (Fin N ⊕ Fin N) K) (hl : ∀ j, map (algebraMap k K) (law j) = law' j)
    (hl' : ∀ j, constantCoeff (law' j) = 0) (f : K) :
    _root_.Desingularization.SemistableReduction.BallPresentations.compExpand (Desingularization.Functorial.BigCellPresentations.restrictHom A.coaction ι) (Desingularization.Functorial.BigCellPresentations.restrictHom A.coaction ι) f = subst law' (Desingularization.Functorial.BigCellPresentations.restrictHom A.coaction ι f) := by
  have e'' : (⇑(Desingularization.Functorial.BigCellPresentations.restrictHom A.coaction ι) : K → MvPowerSeries (Fin N) K) =
      fun c' => subst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i)) (A.coaction c') := funext fun c' => Desingularization.Functorial.BigCellPresentations.restrictHom_apply A.coaction ι c'
  have ha : ∀ i, constantCoeff (map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i)) = 0 := fun i => Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι i)
  rw [e'', Desingularization.Functorial.FormalGroupActions.doubleCoord_subst_mulPair μ A _ _ (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι) (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι)]
  beta_reduce
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) (hasSubst_of_constantCoeff_zero hl')]
  congr 1; funext i
  rw [h i, map_subst (hasSubst_of_constantCoeff_zero hlaw)]
  congr 1; funext j; exact hl j

end

section

variable {r L : ℕ}

lemma incl_inl_inr {σ τ : Type} (j : τ) : Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl : σ → σ ⊕ τ) (Sum.inr j) = 0 :=
  Desingularization.Functorial.BigCellPresentations.incl_of_not_mem_range (fun _ h => Sum.inl_ne_inr h)

lemma incl_inr_inl {σ τ : Type} (j : σ) : Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : τ → σ ⊕ τ) (Sum.inl j) = 0 :=
  Desingularization.Functorial.BigCellPresentations.incl_of_not_mem_range (fun _ h => Sum.inr_ne_inl h)

lemma constantCoeff_subst_X {σ τ ρ : Type} [Finite τ] {α : σ → MvPowerSeries τ k} (hα : ∀ j, constantCoeff (α j) = 0)
    (e : τ → ρ) (j : σ) : constantCoeff (subst (fun m => (X (e m) : MvPowerSeries ρ k)) (α j)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) (fun m => constantCoeff_X _) (hα j)

theorem pair_inl (ρ : LinearRepresentationData k r L) (i : GroupCoordinate r L) :
    Desingularization.Functorial.FormalGroupActions.mulPair (formalGroupLaw k r L ρ) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl : CellPosition r → GroupCoordinate r L)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) Sum.inl) i =
      subst (cellFormalGroupLaw k r).mul (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl : CellPosition r → GroupCoordinate r L) i) := by
  set b : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (CellPosition r ⊕ CellPosition r) k :=
    Sum.elim (fun j => subst (fun m => X (Sum.inl m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl : CellPosition r → GroupCoordinate r L) j))
      (fun j => subst (fun m => X (Sum.inr m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl : CellPosition r → GroupCoordinate r L) j)) with hbd
  have hb : ∀ v, constantCoeff (b v) = 0 := by
    rintro (v | v)
    · exact Desingularization.Functorial.BigCellPresentations.constantCoeff_subst_X (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar _) _ v
    · exact Desingularization.Functorial.BigCellPresentations.constantCoeff_subst_X (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar _) _ v
  have hXl := hasSubst_of_constantCoeff_zero (fun m : CellPosition r => (constantCoeff_X (Sum.inl m) :
    constantCoeff (X (Sum.inl m) : MvPowerSeries (CellPosition r ⊕ CellPosition r) k) = 0))
  have hXr := hasSubst_of_constantCoeff_zero (fun m : CellPosition r => (constantCoeff_X (Sum.inr m) :
    constantCoeff (X (Sum.inr m) : MvPowerSeries (CellPosition r ⊕ CellPosition r) k) = 0))
  rcases i with p | l
  · show subst b (groupLaw ρ (Sum.inl p)) = _
    rw [subst_groupLaw_cell ρ hb, Desingularization.Functorial.BigCellPresentations.incl_self Sum.inl_injective, subst_X (hasSubst_of_constantCoeff_zero (cellFormalGroupLaw k r).constantCoeff_mul)]
    have e : (Sum.elim (fun q => b (Sum.inl (Sum.inl q))) (fun q => b (Sum.inr (Sum.inl q))) :
        CellPosition r ⊕ CellPosition r → MvPowerSeries (CellPosition r ⊕ CellPosition r) k) = X := by
      funext v; rcases v with q | q
      · simp only [Sum.elim_inl, hbd, Desingularization.Functorial.BigCellPresentations.incl_self Sum.inl_injective, subst_X hXl]
      · simp only [Sum.elim_inr, Sum.elim_inl, hbd, Desingularization.Functorial.BigCellPresentations.incl_self Sum.inl_injective, subst_X hXr]
    rw [e, subst_self]
    rfl
  · show subst b (groupLaw ρ (Sum.inr l)) = _
    rw [subst_groupLaw_translation ρ hb, Desingularization.Functorial.BigCellPresentations.incl_inl_inr, subst_zero_of_hasSubst (hasSubst_of_constantCoeff_zero (cellFormalGroupLaw k r).constantCoeff_mul)]
    simp only [hbd, Sum.elim_inr, Sum.elim_inl, Desingularization.Functorial.BigCellPresentations.incl_inl_inr, subst_zero_of_hasSubst hXl, subst_zero_of_hasSubst hXr, mul_zero,
      Finset.sum_const_zero, add_zero]

variable (r) in
def diagonalPosition (i : Fin (r + 2)) : CellPosition r := ⟨(i, i), (mem_support_cellLetters r i i).mpr (Or.inl rfl)⟩

variable (r) in
def lowerPosition (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) (j : Fin m.val) : CellPosition r :=
  ⟨(m, ⟨j.val, by have := j.2; omega⟩), (mem_support_cellLetters r _ _).mpr (Or.inr ⟨hm.2, by have := j.2; show j.val < r; omega⟩)⟩

variable (r) in
def upperPosition (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) (j : Fin m.val) : CellPosition r :=
  ⟨(⟨j.val, by have := j.2; omega⟩, m), (mem_support_cellLetters r _ _).mpr (Or.inr ⟨by have := j.2; show j.val < r; omega, hm.2⟩)⟩

lemma diagonalPosition_injective : Function.Injective (Desingularization.Functorial.BigCellPresentations.diagonalPosition r) := fun i j h => by
  have := congrArg (fun q : CellPosition r => q.1.1) h; simpa [Desingularization.Functorial.BigCellPresentations.diagonalPosition] using this

lemma lowerPosition_injective (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : Function.Injective (Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm) := fun i j h => by
  have := congrArg (fun q : CellPosition r => q.1.2.val) h; simp [Desingularization.Functorial.BigCellPresentations.lowerPosition] at this; exact Fin.ext this

lemma upperPosition_injective (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : Function.Injective (Desingularization.Functorial.BigCellPresentations.upperPosition r m hm) := fun i j h => by
  have := congrArg (fun q : CellPosition r => q.1.1.val) h; simp [Desingularization.Functorial.BigCellPresentations.upperPosition] at this; exact Fin.ext this

lemma bounds_of_mem_middleIndices {m : Fin (r + 2)} (h : m ∈ middleIndices r) : 0 < m.val ∧ m.val < r := by
  simpa [middleIndices] using h

lemma lowerSet_mem_letters {m : Fin (r + 2)} (h : m ∈ middleIndices r) : rowBelowDiagonal m ∈ cellLetters r := by
  rw [cellLetters, List.mem_reverse, reversedCellLetters]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))

lemma upperSet_mem_letters {m : Fin (r + 2)} (h : m ∈ middleIndices r) : columnAboveDiagonal m ∈ cellLetters r := by
  rw [cellLetters, List.mem_reverse, reversedCellLetters]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem h))

lemma diagonalSet_mem_letters : diagonalPositions (r + 2) ∈ cellLetters r := by
  rw [cellLetters, List.mem_reverse, reversedCellLetters]; exact List.mem_cons_self

lemma letterMatrix_apply {σ' : Type} (w : CellPosition r → MvPowerSeries σ' k) (p : CellPosition r) : positionMatrix k r w p.1.1 p.1.2 = w p := by
  simp [positionMatrix, p.2]

end

section

variable {r L : ℕ}

noncomputable def additiveLaw (N : ℕ) (j : Fin N) : MvPowerSeries (Fin N ⊕ Fin N) k := X (Sum.inl j) + X (Sum.inr j)

noncomputable def multiplicativeLaw (N : ℕ) (j : Fin N) : MvPowerSeries (Fin N ⊕ Fin N) k :=
  X (Sum.inl j) + X (Sum.inr j) + X (Sum.inl j) * X (Sum.inr j)

lemma constantCoeff_additiveLaw (N : ℕ) (j : Fin N) : constantCoeff (Desingularization.Functorial.BigCellPresentations.additiveLaw (k := k) N j) = 0 := by simp [Desingularization.Functorial.BigCellPresentations.additiveLaw]
lemma constantCoeff_multiplicativeLaw (N : ℕ) (j : Fin N) : constantCoeff (Desingularization.Functorial.BigCellPresentations.multiplicativeLaw (k := k) N j) = 0 := by simp [Desingularization.Functorial.BigCellPresentations.multiplicativeLaw]

lemma hasSubst_X_inl (N : ℕ) : HasSubst (fun m : Fin N => (X (Sum.inl m) : MvPowerSeries (Fin N ⊕ Fin N) k)) :=
  hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
lemma hasSubst_X_inr (N : ℕ) : HasSubst (fun m : Fin N => (X (Sum.inr m) : MvPowerSeries (Fin N ⊕ Fin N) k)) :=
  hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _

lemma letterMatrix_subst_X {N : ℕ} (ι : Fin N → CellPosition r) (S : Finset (Fin (r + 2) × Fin (r + 2)))
    (hS : ∀ q : CellPosition r, q.1 ∈ S ↔ ∃ j, ι j = q) {e : Fin N → Fin N ⊕ Fin N} :
    positionMatrix k r (fun q => subst (fun m => (X (e m) : MvPowerSeries (Fin N ⊕ Fin N) k)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι q)) =
      mask S (positionMatrix k r (fun q => subst (fun m => (X (e m) : MvPowerSeries (Fin N ⊕ Fin N) k)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι q))) := by
  have hs : HasSubst (fun m => (X (e m) : MvPowerSeries (Fin N ⊕ Fin N) k)) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
  ext a b
  simp only [mask, positionMatrix, Matrix.of_apply]
  by_cases hab : (a, b) ∈ S
  · rw [if_pos hab]
  · rw [if_neg hab]
    split_ifs with h
    · rw [Desingularization.Functorial.BigCellPresentations.incl_of_not_mem_range (fun j hj => hab ((hS ⟨(a, b), h⟩).mpr ⟨j, hj⟩)), subst_zero_of_hasSubst hs]
    · rfl

theorem pair_additive {N : ℕ} (ι : Fin N → CellPosition r) (hι : Function.Injective ι) (S : Finset (Fin (r + 2) × Fin (r + 2)))
    (hS : ∀ q : CellPosition r, q.1 ∈ S ↔ ∃ j, ι j = q)
    (hadd : ∀ x y : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries (Fin N ⊕ Fin N) k), EntriesOrderAtLeast 1 x → EntriesOrderAtLeast 1 y →
      chartProduct (cellLetters r) (mask S x) (mask S y) = mask S (x + y)) (p : CellPosition r) :
    Desingularization.Functorial.FormalGroupActions.mulPair (cellFormalGroupLaw k r) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) p = subst (Desingularization.Functorial.BigCellPresentations.additiveLaw N) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι p) := by
  set w1 : CellPosition r → MvPowerSeries (Fin N ⊕ Fin N) k := fun q => subst (fun m => X (Sum.inl m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι q)
  set w2 : CellPosition r → MvPowerSeries (Fin N ⊕ Fin N) k := fun q => subst (fun m => X (Sum.inr m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι q)
  have h1 : ∀ q, constantCoeff (w1 q) = 0 := fun q => Desingularization.Functorial.BigCellPresentations.constantCoeff_subst_X (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι) _ q
  have h2 : ∀ q, constantCoeff (w2 q) = 0 := fun q => Desingularization.Functorial.BigCellPresentations.constantCoeff_subst_X (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar ι) _ q
  have key := congrFun (congrFun (positionMatrix_formalLaw h1 h2) p.1.1) p.1.2
  rw [Desingularization.Functorial.BigCellPresentations.letterMatrix_apply] at key
  show subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) p) = _
  have hm1 : positionMatrix k r w1 = mask S (positionMatrix k r w1) := Desingularization.Functorial.BigCellPresentations.letterMatrix_subst_X (e := Sum.inl) ι S hS
  have hm2 : positionMatrix k r w2 = mask S (positionMatrix k r w2) := Desingularization.Functorial.BigCellPresentations.letterMatrix_subst_X (e := Sum.inr) ι S hS
  have hm : chartProduct (cellLetters r) (positionMatrix k r w2) (positionMatrix k r w1) = mask S (positionMatrix k r w2 + positionMatrix k r w1) := by
    calc chartProduct (cellLetters r) (positionMatrix k r w2) (positionMatrix k r w1) = chartProduct (cellLetters r) (mask S (positionMatrix k r w2)) (mask S (positionMatrix k r w1)) := by
          rw [← hm1, ← hm2]
      _ = _ := hadd _ _ (entriesOrderAtLeast_positionMatrix h2) (entriesOrderAtLeast_positionMatrix h1)
  rw [key, hm]
  simp only [mask, Matrix.of_apply, Matrix.add_apply]
  by_cases hp : ∃ j, ι j = p
  · obtain ⟨j, rfl⟩ := hp
    rw [if_pos ((hS _).mpr ⟨j, rfl⟩), Desingularization.Functorial.BigCellPresentations.letterMatrix_apply, Desingularization.Functorial.BigCellPresentations.letterMatrix_apply]
    simp only [w1, w2, Desingularization.Functorial.BigCellPresentations.incl_self hι, subst_X (Desingularization.Functorial.BigCellPresentations.hasSubst_X_inl N), subst_X (Desingularization.Functorial.BigCellPresentations.hasSubst_X_inr N),
      subst_X (hasSubst_of_constantCoeff_zero (Desingularization.Functorial.BigCellPresentations.constantCoeff_additiveLaw (k := k) N)), Desingularization.Functorial.BigCellPresentations.additiveLaw]
    ring
  · rw [if_neg (fun h => hp ((hS p).mp h)), Desingularization.Functorial.BigCellPresentations.incl_of_not_mem_range (fun j hj => hp ⟨j, hj⟩),
      subst_zero_of_hasSubst (hasSubst_of_constantCoeff_zero (Desingularization.Functorial.BigCellPresentations.constantCoeff_additiveLaw (k := k) N))]

theorem pair_multiplicative (p : CellPosition r) :
    Desingularization.Functorial.FormalGroupActions.mulPair (cellFormalGroupLaw k r) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Desingularization.Functorial.BigCellPresentations.diagonalPosition r)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Desingularization.Functorial.BigCellPresentations.diagonalPosition r)) p = subst (Desingularization.Functorial.BigCellPresentations.multiplicativeLaw (r + 2)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Desingularization.Functorial.BigCellPresentations.diagonalPosition r) p) := by
  set N := r + 2
  set w1 : CellPosition r → MvPowerSeries (Fin N ⊕ Fin N) k := fun q => subst (fun m => X (Sum.inl m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Desingularization.Functorial.BigCellPresentations.diagonalPosition r) q)
  set w2 : CellPosition r → MvPowerSeries (Fin N ⊕ Fin N) k := fun q => subst (fun m => X (Sum.inr m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Desingularization.Functorial.BigCellPresentations.diagonalPosition r) q)
  have h1 : ∀ q, constantCoeff (w1 q) = 0 := fun q => Desingularization.Functorial.BigCellPresentations.constantCoeff_subst_X (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar _) _ q
  have h2 : ∀ q, constantCoeff (w2 q) = 0 := fun q => Desingularization.Functorial.BigCellPresentations.constantCoeff_subst_X (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar _) _ q
  have hS : ∀ q : CellPosition r, q.1 ∈ diagonalPositions (r + 2) ↔ ∃ j, Desingularization.Functorial.BigCellPresentations.diagonalPosition r j = q := by
    intro q
    simp only [diagonalPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨q.1.1, Subtype.ext (Prod.ext rfl h)⟩
    · rintro ⟨j, rfl⟩; rfl
  have key := congrFun (congrFun (positionMatrix_formalLaw h1 h2) p.1.1) p.1.2
  rw [Desingularization.Functorial.BigCellPresentations.letterMatrix_apply] at key
  show subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) p) = _
  have hm1 : positionMatrix k r w1 = mask (diagonalPositions (r + 2)) (positionMatrix k r w1) := Desingularization.Functorial.BigCellPresentations.letterMatrix_subst_X (e := Sum.inl) (Desingularization.Functorial.BigCellPresentations.diagonalPosition r) _ hS
  have hm2 : positionMatrix k r w2 = mask (diagonalPositions (r + 2)) (positionMatrix k r w2) := Desingularization.Functorial.BigCellPresentations.letterMatrix_subst_X (e := Sum.inr) (Desingularization.Functorial.BigCellPresentations.diagonalPosition r) _ hS
  have hm0 : chartProduct (cellLetters r) (positionMatrix k r w2) (positionMatrix k r w1) p.1.1 p.1.2 =
      chartProduct (cellLetters r) (mask (diagonalPositions (r + 2)) (positionMatrix k r w2)) (mask (diagonalPositions (r + 2)) (positionMatrix k r w1)) p.1.1 p.1.2 := by
    rw [← hm1, ← hm2]
  rw [key, hm0, chartProduct_diagonalPositions (cellLetters r) (isClosedDisjointFamily_cellLetters r) Desingularization.Functorial.BigCellPresentations.diagonalSet_mem_letters (entriesOrderAtLeast_positionMatrix h2) (entriesOrderAtLeast_positionMatrix h1) p.1.1 p.1.2]
  by_cases hp : ∃ j, Desingularization.Functorial.BigCellPresentations.diagonalPosition r j = p
  · obtain ⟨j, rfl⟩ := hp
    have e1 : ∀ w : CellPosition r → MvPowerSeries (Fin N ⊕ Fin N) k, positionMatrix k r w j j = w (Desingularization.Functorial.BigCellPresentations.diagonalPosition r j) := fun w => Desingularization.Functorial.BigCellPresentations.letterMatrix_apply w (Desingularization.Functorial.BigCellPresentations.diagonalPosition r j)
    simp only [Desingularization.Functorial.BigCellPresentations.diagonalPosition, if_true]
    rw [show ((⟨(j, j), (mem_support_cellLetters r j j).mpr (Or.inl rfl)⟩ : CellPosition r)) = Desingularization.Functorial.BigCellPresentations.diagonalPosition r j from rfl, e1, e1]
    simp only [w1, w2, Desingularization.Functorial.BigCellPresentations.incl_self Desingularization.Functorial.BigCellPresentations.diagonalPosition_injective, subst_X (Desingularization.Functorial.BigCellPresentations.hasSubst_X_inl N), subst_X (Desingularization.Functorial.BigCellPresentations.hasSubst_X_inr N)]
    rw [subst_X (hasSubst_of_constantCoeff_zero (Desingularization.Functorial.BigCellPresentations.constantCoeff_multiplicativeLaw (k := k) (r + 2))), Desingularization.Functorial.BigCellPresentations.multiplicativeLaw]
    ring
  · have hne : p.1.1 ≠ p.1.2 := fun h => hp ⟨p.1.1, Subtype.ext (Prod.ext rfl h)⟩
    rw [if_neg hne, Desingularization.Functorial.BigCellPresentations.incl_of_not_mem_range (fun j hj => hp ⟨j, hj⟩),
      subst_zero_of_hasSubst (hasSubst_of_constantCoeff_zero (Desingularization.Functorial.BigCellPresentations.constantCoeff_multiplicativeLaw (k := k) N))]

theorem pair_translation (ρ : LinearRepresentationData k r L) (i : GroupCoordinate r L) :
    Desingularization.Functorial.FormalGroupActions.mulPair (formalGroupLaw k r L ρ) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) Sum.inr) i =
      subst (Desingularization.Functorial.BigCellPresentations.additiveLaw L) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L) i) := by
  set b : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (Fin L ⊕ Fin L) k :=
    Sum.elim (fun j => subst (fun m => X (Sum.inl m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L) j))
      (fun j => subst (fun m => X (Sum.inr m)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L) j)) with hbd
  have hb : ∀ v, constantCoeff (b v) = 0 := by
    rintro (v | v)
    · exact Desingularization.Functorial.BigCellPresentations.constantCoeff_subst_X (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar _) _ v
    · exact Desingularization.Functorial.BigCellPresentations.constantCoeff_subst_X (Desingularization.Functorial.FormalGroupActions.constantCoeff_inclusionVar _) _ v
  have hA := hasSubst_of_constantCoeff_zero (Desingularization.Functorial.BigCellPresentations.constantCoeff_additiveLaw (k := k) L)
  rcases i with p | l
  · show subst b (groupLaw ρ (Sum.inl p)) = _
    rw [subst_groupLaw_cell ρ hb, Desingularization.Functorial.BigCellPresentations.incl_inr_inl, subst_zero_of_hasSubst hA]
    have e : (Sum.elim (fun q => b (Sum.inl (Sum.inl q))) (fun q => b (Sum.inr (Sum.inl q))) :
        CellPosition r ⊕ CellPosition r → MvPowerSeries (Fin L ⊕ Fin L) k) = fun _ => 0 := by
      funext v; rcases v with q | q <;>
        simp only [Sum.elim_inl, Sum.elim_inr, hbd, Desingularization.Functorial.BigCellPresentations.incl_inr_inl, subst_zero_of_hasSubst (Desingularization.Functorial.BigCellPresentations.hasSubst_X_inl L), subst_zero_of_hasSubst (Desingularization.Functorial.BigCellPresentations.hasSubst_X_inr L)]
    rw [e, show (fun _ : CellPosition r ⊕ CellPosition r => (0 : MvPowerSeries (Fin L ⊕ Fin L) k)) = 0 from rfl,
      subst_zero_eq_C_constantCoeff, constantCoeff_formalLaw (cellLetters r) (isClosedDisjointFamily_cellLetters r)]
    simp
  · show subst b (groupLaw ρ (Sum.inr l)) = _
    rw [subst_groupLaw_translation ρ hb, Desingularization.Functorial.BigCellPresentations.incl_self Sum.inr_injective, subst_X hA]
    have e : (fun q : CellPosition r => subst (fun m => (X (Sum.inr m) : MvPowerSeries (Fin L ⊕ Fin L) k))
        (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L) (Sum.inl q))) = fun _ => 0 := by
      funext q; rw [Desingularization.Functorial.BigCellPresentations.incl_inr_inl, subst_zero_of_hasSubst (Desingularization.Functorial.BigCellPresentations.hasSubst_X_inr L)]
    simp only [hbd, Sum.elim_inr, Sum.elim_inl, Desingularization.Functorial.BigCellPresentations.incl_self Sum.inr_injective, subst_X (Desingularization.Functorial.BigCellPresentations.hasSubst_X_inl L), subst_X (Desingularization.Functorial.BigCellPresentations.hasSubst_X_inr L)]
    rw [e]
    simp only [representationSeries_at_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Desingularization.Functorial.BigCellPresentations.additiveLaw]
    ring

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma mem_middleIndices {m : Fin (r + 2)} (h : 0 < m.val ∧ m.val < r) : m ∈ middleIndices r := by
  simp only [middleIndices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; exact h

lemma mem_lowerSet_iff (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) (q : CellPosition r) :
    q.1 ∈ rowBelowDiagonal m ↔ ∃ j, Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm j = q := by
  simp only [rowBelowDiagonal, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨q.1.2.val, Fin.lt_def.mp h2⟩, Subtype.ext (Prod.ext h1.symm (Fin.ext rfl))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨rfl, Fin.lt_def.mpr (by simp [Desingularization.Functorial.BigCellPresentations.lowerPosition])⟩

lemma mem_upperSet_iff (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) (q : CellPosition r) :
    q.1 ∈ columnAboveDiagonal m ↔ ∃ j, Desingularization.Functorial.BigCellPresentations.upperPosition r m hm j = q := by
  simp only [columnAboveDiagonal, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨q.1.1.val, Fin.lt_def.mp h2⟩, Subtype.ext (Prod.ext (Fin.ext rfl) h1.symm)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨rfl, Fin.lt_def.mpr (by simp [Desingularization.Functorial.BigCellPresentations.upperPosition])⟩

variable (hA : IsRationalAction ρ α)

noncomputable def cellAction : Desingularization.Functorial.FormalGroupActions.FormalGroupAction (cellFormalGroupLaw k r) K := Desingularization.Functorial.BigCellPresentations.subAction (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA) (cellFormalGroupLaw k r) Sum.inl (Desingularization.Functorial.BigCellPresentations.pair_inl ρ)

noncomputable def torusPart : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K := Desingularization.Functorial.BigCellPresentations.restrictedPresentation (Desingularization.Functorial.BigCellPresentations.cellAction hA).coaction (Desingularization.Functorial.BigCellPresentations.cellAction hA).constantCoeff_coaction (Desingularization.Functorial.BigCellPresentations.diagonalPosition r) 1 (fun _ => true)

noncomputable def lowerPart (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K :=
  Desingularization.Functorial.BigCellPresentations.restrictedPresentation (Desingularization.Functorial.BigCellPresentations.cellAction hA).coaction (Desingularization.Functorial.BigCellPresentations.cellAction hA).constantCoeff_coaction (Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm) 0 (fun _ => false)

noncomputable def upperPart (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K :=
  Desingularization.Functorial.BigCellPresentations.restrictedPresentation (Desingularization.Functorial.BigCellPresentations.cellAction hA).coaction (Desingularization.Functorial.BigCellPresentations.cellAction hA).constantCoeff_coaction (Desingularization.Functorial.BigCellPresentations.upperPosition r m hm) 0 (fun _ => false)

noncomputable def translationPart : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K := Desingularization.Functorial.BigCellPresentations.restrictedPresentation (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).constantCoeff_coaction (Sum.inr : Fin L → GroupCoordinate r L) 0
  (fun _ => false)

noncomputable def torusTag : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (CellPosition r) := ⟨Desingularization.Functorial.BigCellPresentations.torusPart hA, Desingularization.Functorial.BigCellPresentations.diagonalPosition r⟩
noncomputable def lowerTag (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (CellPosition r) := ⟨Desingularization.Functorial.BigCellPresentations.lowerPart hA m hm, Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm⟩
noncomputable def upperTag (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (CellPosition r) := ⟨Desingularization.Functorial.BigCellPresentations.upperPart hA m hm, Desingularization.Functorial.BigCellPresentations.upperPosition r m hm⟩
noncomputable def blockTags : List (_root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (CellPosition r)) :=
  (middleIndices r).pmap (Desingularization.Functorial.BigCellPresentations.lowerTag hA) (fun _ h => Desingularization.Functorial.BigCellPresentations.bounds_of_mem_middleIndices h) ++ (middleIndices r).pmap (Desingularization.Functorial.BigCellPresentations.upperTag hA) (fun _ h => Desingularization.Functorial.BigCellPresentations.bounds_of_mem_middleIndices h)

noncomputable def blockParts : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) := _root_.Desingularization.FunctorialResolution.TaggedPresentations.presentations (Desingularization.Functorial.BigCellPresentations.blockTags hA)

noncomputable def laterParts : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) := [Desingularization.Functorial.BigCellPresentations.translationPart hA]

lemma torusPart_apply (f : K) : (Desingularization.Functorial.BigCellPresentations.torusPart hA).τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.BigCellPresentations.cellAction hA).coaction (Desingularization.Functorial.BigCellPresentations.diagonalPosition r) f :=
  Desingularization.Functorial.BigCellPresentations.restrictedPresentation_apply _ (Desingularization.Functorial.BigCellPresentations.cellAction hA).constantCoeff_coaction _ _ _ f

lemma tag_apply : ∀ t ∈ Desingularization.Functorial.BigCellPresentations.torusTag hA :: Desingularization.Functorial.BigCellPresentations.blockTags hA, ∀ f, t.1.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.BigCellPresentations.cellAction hA).coaction t.2 f := by
  intro t ht f
  simp only [Desingularization.Functorial.BigCellPresentations.blockTags, List.mem_cons, List.mem_append, List.mem_pmap] at ht
  rcases ht with rfl | ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩ <;> exact Desingularization.Functorial.BigCellPresentations.restrictedPresentation_apply _ (Desingularization.Functorial.BigCellPresentations.cellAction hA).constantCoeff_coaction _ _ _ f

lemma letter_eq_of (t : _root_.Desingularization.FunctorialResolution.TaggedPresentations.TaggedPresentation k K (CellPosition r)) (S : Finset (Fin (r + 2) × Fin (r + 2)))
    (hS : ∀ q : CellPosition r, q.1 ∈ S ↔ ∃ j, t.2 j = q) (hsub : S ⊆ support (cellLetters r)) : _root_.Desingularization.FunctorialResolution.TaggedPresentations.positions t = S := by
  ext x
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    rw [← hj]; exact (hS (t.2 j)).mpr ⟨j, rfl⟩
  · intro h
    obtain ⟨j, hj⟩ := (hS ⟨x, hsub h⟩).mp h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [hj]⟩

lemma mem_diagonalSet_iff (q : CellPosition r) : q.1 ∈ diagonalPositions (r + 2) ↔ ∃ j, Desingularization.Functorial.BigCellPresentations.diagonalPosition r j = q := by
  simp only [diagonalPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨q.1.1, Subtype.ext (Prod.ext rfl h)⟩
  · rintro ⟨j, rfl⟩; rfl

lemma letter_torusTag : _root_.Desingularization.FunctorialResolution.TaggedPresentations.positions (Desingularization.Functorial.BigCellPresentations.torusTag hA) = diagonalPositions (r + 2) :=
  Desingularization.Functorial.BigCellPresentations.letter_eq_of _ _ Desingularization.Functorial.BigCellPresentations.mem_diagonalSet_iff (fun x hx => by
    simp only [diagonalPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [show x = (x.1, x.2) from rfl, mem_support_cellLetters]; exact Or.inl hx)

lemma letter_lowerTag (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : _root_.Desingularization.FunctorialResolution.TaggedPresentations.positions (Desingularization.Functorial.BigCellPresentations.lowerTag hA m hm) = rowBelowDiagonal m :=
  Desingularization.Functorial.BigCellPresentations.letter_eq_of _ _ (Desingularization.Functorial.BigCellPresentations.mem_lowerSet_iff m hm) (fun x hx => by
    simp only [rowBelowDiagonal, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [show x = (x.1, x.2) from rfl, mem_support_cellLetters]; right
    exact ⟨hx.1 ▸ hm.2, by have := Fin.lt_def.mp hx.2; omega⟩)

lemma letter_upperTag (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : _root_.Desingularization.FunctorialResolution.TaggedPresentations.positions (Desingularization.Functorial.BigCellPresentations.upperTag hA m hm) = columnAboveDiagonal m :=
  Desingularization.Functorial.BigCellPresentations.letter_eq_of _ _ (Desingularization.Functorial.BigCellPresentations.mem_upperSet_iff m hm) (fun x hx => by
    simp only [columnAboveDiagonal, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [show x = (x.1, x.2) from rfl, mem_support_cellLetters]; right
    exact ⟨by have := Fin.lt_def.mp hx.2; omega, hx.1 ▸ hm.2⟩)

lemma map_letter_tags : (Desingularization.Functorial.BigCellPresentations.torusTag hA :: Desingularization.Functorial.BigCellPresentations.blockTags hA).map _root_.Desingularization.FunctorialResolution.TaggedPresentations.positions = reversedCellLetters r := by
  have h1 : (fun m hm => _root_.Desingularization.FunctorialResolution.TaggedPresentations.positions (Desingularization.Functorial.BigCellPresentations.lowerTag hA m hm)) = (fun (m : Fin (r + 2)) (_ : 0 < m.val ∧ m.val < r) => rowBelowDiagonal m) := by
    funext m hm; exact Desingularization.Functorial.BigCellPresentations.letter_lowerTag hA m hm
  have h2 : (fun m hm => _root_.Desingularization.FunctorialResolution.TaggedPresentations.positions (Desingularization.Functorial.BigCellPresentations.upperTag hA m hm)) = (fun (m : Fin (r + 2)) (_ : 0 < m.val ∧ m.val < r) => columnAboveDiagonal m) := by
    funext m hm; exact Desingularization.Functorial.BigCellPresentations.letter_upperTag hA m hm
  rw [List.map_cons, Desingularization.Functorial.BigCellPresentations.blockTags, List.map_append, List.map_pmap, List.map_pmap, h1, h2, List.pmap_eq_map,
    List.pmap_eq_map, Desingularization.Functorial.BigCellPresentations.letter_torusTag, reversedCellLetters]

theorem blocks_absorbing : ∀ p ∈ Desingularization.Functorial.BigCellPresentations.torusPart hA :: Desingularization.Functorial.BigCellPresentations.blockParts hA, Desingularization.Functorial.TorusFamilyChains.AbsorbsPresentation (Desingularization.Functorial.BigCellPresentations.torusPart hA :: Desingularization.Functorial.BigCellPresentations.blockParts hA) p :=
  _root_.Desingularization.FunctorialResolution.TaggedPresentations.absorbs_of_bigCell_action (isClosedDisjointFamily_cellLetters r) (Desingularization.Functorial.BigCellPresentations.cellAction hA) (Desingularization.Functorial.BigCellPresentations.torusTag hA :: Desingularization.Functorial.BigCellPresentations.blockTags hA) (Desingularization.Functorial.BigCellPresentations.tag_apply hA)
    (by rw [Desingularization.Functorial.BigCellPresentations.map_letter_tags, cellLetters])

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hA : IsRationalAction ρ α)

theorem restrictedPresentation_group {σ : Type} [Fintype σ] {μ : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k σ} (A : Desingularization.Functorial.FormalGroupActions.FormalGroupAction μ K) {N : ℕ} (ι : Fin N → σ) (c : k)
    (ε : Fin N → Bool) (law : Fin N → MvPowerSeries (Fin N ⊕ Fin N) k) (hlaw : ∀ j, constantCoeff (law j) = 0)
    (h : ∀ i, Desingularization.Functorial.FormalGroupActions.mulPair μ (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) i = subst law (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i))
    (hl : ∀ j, map (algebraMap k K) (law j) = X (Sum.inl j) + X (Sum.inr j) +
      (if ε j then C (algebraMap k K c) * X (Sum.inl j) * X (Sum.inr j) else 0)) :
    (Desingularization.Functorial.BigCellPresentations.restrictedPresentation A.coaction A.constantCoeff_coaction ι c ε).IsGroupLaw := by
  intro f
  exact Desingularization.Functorial.BigCellPresentations.group_of_law A ι law hlaw h _ hl (fun j => by rw [← hl j]; exact Desingularization.Functorial.FormalGroupActions.constantCoeff_map_eq_zero (hlaw j)) f

theorem torusPart_group : (Desingularization.Functorial.BigCellPresentations.torusPart hA).IsGroupLaw :=
  Desingularization.Functorial.BigCellPresentations.restrictedPresentation_group (Desingularization.Functorial.BigCellPresentations.cellAction hA) (Desingularization.Functorial.BigCellPresentations.diagonalPosition r) 1 (fun _ => true) (Desingularization.Functorial.BigCellPresentations.multiplicativeLaw (r + 2)) (Desingularization.Functorial.BigCellPresentations.constantCoeff_multiplicativeLaw _) Desingularization.Functorial.BigCellPresentations.pair_multiplicative
    (fun j => by simp [Desingularization.Functorial.BigCellPresentations.multiplicativeLaw, map_X])

theorem lowerPart_group (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : (Desingularization.Functorial.BigCellPresentations.lowerPart hA m hm).IsGroupLaw :=
  Desingularization.Functorial.BigCellPresentations.restrictedPresentation_group (Desingularization.Functorial.BigCellPresentations.cellAction hA) (Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm) 0 (fun _ => false) (Desingularization.Functorial.BigCellPresentations.additiveLaw m.val) (Desingularization.Functorial.BigCellPresentations.constantCoeff_additiveLaw _)
    (Desingularization.Functorial.BigCellPresentations.pair_additive (Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm) (Desingularization.Functorial.BigCellPresentations.lowerPosition_injective m hm) (rowBelowDiagonal m) (Desingularization.Functorial.BigCellPresentations.mem_lowerSet_iff m hm)
      (fun x y hx hy => chartProduct_rowBelowDiagonal (cellLetters r) (isClosedDisjointFamily_cellLetters r) (Desingularization.Functorial.BigCellPresentations.lowerSet_mem_letters (Desingularization.Functorial.BigCellPresentations.mem_middleIndices hm)) hx hy))
    (fun j => by simp [Desingularization.Functorial.BigCellPresentations.additiveLaw, map_X])

theorem upperPart_group (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : (Desingularization.Functorial.BigCellPresentations.upperPart hA m hm).IsGroupLaw :=
  Desingularization.Functorial.BigCellPresentations.restrictedPresentation_group (Desingularization.Functorial.BigCellPresentations.cellAction hA) (Desingularization.Functorial.BigCellPresentations.upperPosition r m hm) 0 (fun _ => false) (Desingularization.Functorial.BigCellPresentations.additiveLaw m.val) (Desingularization.Functorial.BigCellPresentations.constantCoeff_additiveLaw _)
    (Desingularization.Functorial.BigCellPresentations.pair_additive (Desingularization.Functorial.BigCellPresentations.upperPosition r m hm) (Desingularization.Functorial.BigCellPresentations.upperPosition_injective m hm) (columnAboveDiagonal m) (Desingularization.Functorial.BigCellPresentations.mem_upperSet_iff m hm)
      (fun x y hx hy => chartProduct_columnAboveDiagonal (cellLetters r) (isClosedDisjointFamily_cellLetters r) (Desingularization.Functorial.BigCellPresentations.upperSet_mem_letters (Desingularization.Functorial.BigCellPresentations.mem_middleIndices hm)) hx hy))
    (fun j => by simp [Desingularization.Functorial.BigCellPresentations.additiveLaw, map_X])

theorem translationPart_group : (Desingularization.Functorial.BigCellPresentations.translationPart hA).IsGroupLaw :=
  Desingularization.Functorial.BigCellPresentations.restrictedPresentation_group (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA) (Sum.inr : Fin L → GroupCoordinate r L) 0 (fun _ => false) (Desingularization.Functorial.BigCellPresentations.additiveLaw L) (Desingularization.Functorial.BigCellPresentations.constantCoeff_additiveLaw _) (Desingularization.Functorial.BigCellPresentations.pair_translation ρ)
    (fun j => by simp [Desingularization.Functorial.BigCellPresentations.additiveLaw, map_X])

lemma torusPart_T : (Desingularization.Functorial.BigCellPresentations.torusPart hA).T = 1 := map_one _
lemma torusPart_sign (i : Fin (Desingularization.Functorial.BigCellPresentations.torusPart hA).N) : (Desingularization.Functorial.BigCellPresentations.torusPart hA).ε i = true := rfl
lemma torusPart_rank : (Desingularization.Functorial.BigCellPresentations.torusPart hA).N = r + 2 := rfl

lemma mem_blockParts {q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} (hq : q ∈ Desingularization.Functorial.BigCellPresentations.blockParts hA) :
    ∃ m, ∃ hm : 0 < m.val ∧ m.val < r, q = Desingularization.Functorial.BigCellPresentations.lowerPart hA m hm ∨ q = Desingularization.Functorial.BigCellPresentations.upperPart hA m hm := by
  simp only [Desingularization.Functorial.BigCellPresentations.blockParts, _root_.Desingularization.FunctorialResolution.TaggedPresentations.presentations, Desingularization.Functorial.BigCellPresentations.blockTags, List.map_append, List.mem_append, List.mem_map, List.mem_pmap] at hq
  rcases hq with ⟨t, ⟨m, hmm, rfl⟩, rfl⟩ | ⟨t, ⟨m, hmm, rfl⟩, rfl⟩
  · exact ⟨m, Desingularization.Functorial.BigCellPresentations.bounds_of_mem_middleIndices hmm, Or.inl rfl⟩
  · exact ⟨m, Desingularization.Functorial.BigCellPresentations.bounds_of_mem_middleIndices hmm, Or.inr rfl⟩

theorem blockParts_group : ∀ q ∈ Desingularization.Functorial.BigCellPresentations.blockParts hA, q.T = 0 ∧ q.IsGroupLaw := by
  intro q hq
  obtain ⟨m, hm, rfl | rfl⟩ := Desingularization.Functorial.BigCellPresentations.mem_blockParts hA hq
  · exact ⟨map_zero _, Desingularization.Functorial.BigCellPresentations.lowerPart_group hA m hm⟩
  · exact ⟨map_zero _, Desingularization.Functorial.BigCellPresentations.upperPart_group hA m hm⟩

theorem laterParts_group : ∀ q ∈ Desingularization.Functorial.BigCellPresentations.laterParts hA, q.T = 0 ∧ q.IsGroupLaw := by
  intro q hq
  simp only [Desingularization.Functorial.BigCellPresentations.laterParts, List.mem_singleton] at hq
  subst hq
  exact ⟨map_zero _, Desingularization.Functorial.BigCellPresentations.translationPart_group hA⟩

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hA : IsRationalAction ρ α)

lemma torusPart_apply_expansion (f : K) : (Desingularization.Functorial.BigCellPresentations.torusPart hA).τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction (Sum.inl ∘ Desingularization.Functorial.BigCellPresentations.diagonalPosition r) f := by
  rw [Desingularization.Functorial.BigCellPresentations.torusPart_apply]; exact Desingularization.Functorial.BigCellPresentations.restrict_restrict _ Sum.inl_injective _ f

lemma lowerPart_apply_expansion (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) (f : K) :
    (Desingularization.Functorial.BigCellPresentations.lowerPart hA m hm).τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction (Sum.inl ∘ Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm) f := by
  rw [show (Desingularization.Functorial.BigCellPresentations.lowerPart hA m hm).τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.BigCellPresentations.cellAction hA).coaction (Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm) f from Desingularization.Functorial.BigCellPresentations.restrictedPresentation_apply _ (Desingularization.Functorial.BigCellPresentations.cellAction hA).constantCoeff_coaction _ _ _ f]
  exact Desingularization.Functorial.BigCellPresentations.restrict_restrict _ Sum.inl_injective _ f

lemma upperPart_apply_expansion (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) (f : K) :
    (Desingularization.Functorial.BigCellPresentations.upperPart hA m hm).τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction (Sum.inl ∘ Desingularization.Functorial.BigCellPresentations.upperPosition r m hm) f := by
  rw [show (Desingularization.Functorial.BigCellPresentations.upperPart hA m hm).τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.BigCellPresentations.cellAction hA).coaction (Desingularization.Functorial.BigCellPresentations.upperPosition r m hm) f from Desingularization.Functorial.BigCellPresentations.restrictedPresentation_apply _ (Desingularization.Functorial.BigCellPresentations.cellAction hA).constantCoeff_coaction _ _ _ f]
  exact Desingularization.Functorial.BigCellPresentations.restrict_restrict _ Sum.inl_injective _ f

lemma translationPart_apply_expansion (f : K) :
    (Desingularization.Functorial.BigCellPresentations.translationPart hA).τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction (Sum.inr : Fin L → GroupCoordinate r L) f :=
  Desingularization.Functorial.BigCellPresentations.restrictedPresentation_apply _ (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).constantCoeff_coaction _ _ _ f

end

end Desingularization.Functorial.BigCellPresentations
