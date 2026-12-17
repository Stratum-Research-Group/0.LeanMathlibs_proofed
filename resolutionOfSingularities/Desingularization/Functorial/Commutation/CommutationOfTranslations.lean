import Desingularization.Functorial.BigCellPresentations.BigCellPresentations
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open MvPowerSeries

universe u

namespace Desingularization.Functorial.Commutation

open Desingularization.SemistableReduction.BallPresentations Desingularization.Functorial.FormalGroupActions Desingularization.FunctorialResolution.BigCellCharts Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.VectorExtensionFormalGroup Desingularization.Functorial.TaylorExpansion Desingularization.SemistableReduction.BallFamilies.FlattenSeries
  Desingularization.Functorial.FractionEvaluation Desingularization.FunctorialResolution.TaggedPresentations Desingularization.Functorial.BigCellPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section

lemma coeff_mul_X {σ : Type} (F : MvPowerSeries σ k) (s : σ) (d : σ →₀ ℕ) :
    coeff d (F * X s) = if Finsupp.single s 1 ≤ d then coeff (d - Finsupp.single s 1) F else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, mul_one]

open Classical in
lemma coeff_subst_inl {P Q : Type} [Finite P] (U : MvPowerSeries P k) (d : (P ⊕ Q) →₀ ℕ)
    (hd : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0) :
    coeff d (subst (fun s => (X (Sum.inl s) : MvPowerSeries (P ⊕ Q) k)) U) = if d = 0 then constantCoeff U else 0 := by
  change coeff d (subst (X ∘ Sum.inl) U) = _
  rw [← MvPowerSeries.rename_eq_subst]
  split_ifs with h0
  · subst h0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_rename]
  · apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨e, rfl⟩
    apply h0
    have he : e = 0 := by
      rw [← hd]
      ext y
      simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    simp [he]

noncomputable def matrixLinearForm {P Q : Type} [Fintype Q] (U : Q → Q → MvPowerSeries P k) (l : Q) : MvPowerSeries (P ⊕ Q) k :=
  ∑ m, subst (fun s => (X (Sum.inl s) : MvPowerSeries (P ⊕ Q) k)) (U l m) * X (Sum.inr m)

theorem matrixLinearForm_spec {P Q : Type} [Finite P] [Fintype Q] [DecidableEq Q] (U : Q → Q → MvPowerSeries P k)
    (hU : ∀ l m, constantCoeff (U l m) = if l = m then 1 else 0) :
    (∀ i (d : (P ⊕ Q) →₀ ℕ), (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 →
      coeff d (Desingularization.Functorial.Commutation.matrixLinearForm U i) = coeff d (X (Sum.inr i))) ∧
    (∀ i (d : (P ⊕ Q) →₀ ℕ), (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (Desingularization.Functorial.Commutation.matrixLinearForm U i) = 0) := by
  classical
  refine ⟨fun i d hd => ?_, fun i d hd => ?_⟩
  · unfold Desingularization.Functorial.Commutation.matrixLinearForm
    rw [map_sum]
    simp_rw [Desingularization.Functorial.Commutation.coeff_mul_X]
    have hsub : ∀ m : Q, (Finsupp.sumFinsuppEquivProdFinsupp (d - Finsupp.single (Sum.inr m) 1)).1 = 0 := by
      intro m
      ext y
      have := congrArg (fun e => e y) hd
      simp only [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      simp [Finsupp.tsub_apply, this]
    simp_rw [Desingularization.Functorial.Commutation.coeff_subst_inl _ _ (hsub _), hU]
    rw [Finset.sum_eq_single i]
    · rw [MvPowerSeries.coeff_X]
      by_cases h : d = Finsupp.single (Sum.inr i) 1
      · simp [h]
      · rw [if_neg h]
        split_ifs with h1 h2 <;> try rfl
        exact absurd (le_antisymm (tsub_eq_zero_iff_le.mp h2) h1) h
    · intro m _ hm
      simp [Ne.symm hm]
    · simp
  · unfold Desingularization.Functorial.Commutation.matrixLinearForm
    rw [map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Desingularization.Functorial.Commutation.coeff_mul_X, if_neg]
    intro hle
    have h1 := hle (Sum.inr m)
    have h2 := congrArg (fun e => e m) hd
    simp only [Finsupp.snd_sumFinsuppEquivProdFinsupp, Finsupp.coe_zero, Pi.zero_apply] at h2
    simp [h2] at h1

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma groupLaw_elim_zero_right {τ : Type} {w : CellPosition r → MvPowerSeries τ k} (hw : ∀ q, constantCoeff (w q) = 0) (p : CellPosition r) :
    subst (Sum.elim w (fun _ => 0)) (formalLaw (k := k) (cellLetters r) p) = w p := by
  have hw' : HasSubst w := MvPowerSeries.hasSubst_of_constantCoeff_zero hw
  have h1 : HasSubst (Sum.elim (fun j : CellPosition r => (X j : MvPowerSeries (CellPosition r) k))
      (fun _ : CellPosition r => (0 : MvPowerSeries (CellPosition r) k))) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
  have hu := (cellFormalGroupLaw k r).unit_right p
  have := congrArg (subst w) hu
  rw [MvPowerSeries.subst_comp_subst_apply h1 hw', MvPowerSeries.subst_X hw'] at this
  rw [← this]
  congr 1
  funext s
  rcases s with s | s
  · simp [MvPowerSeries.subst_X hw']
  · simp [Desingularization.FunctorialResolution.BigCellCharts.subst_zero_of_hasSubst hw']

lemma groupLaw_elim_zero_left {τ : Type} {w : CellPosition r → MvPowerSeries τ k} (hw : ∀ q, constantCoeff (w q) = 0) (p : CellPosition r) :
    subst (Sum.elim (fun _ => 0) w) (formalLaw (k := k) (cellLetters r) p) = w p := by
  have hw' : HasSubst w := MvPowerSeries.hasSubst_of_constantCoeff_zero hw
  have h1 : HasSubst (Sum.elim (fun _ : CellPosition r => (0 : MvPowerSeries (CellPosition r) k))
      (fun j : CellPosition r => (X j : MvPowerSeries (CellPosition r) k))) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
  have hu := (cellFormalGroupLaw k r).unit_left p
  have := congrArg (subst w) hu
  rw [MvPowerSeries.subst_comp_subst_apply h1 hw', MvPowerSeries.subst_X hw'] at this
  rw [← this]
  congr 1
  funext s
  rcases s with s | s
  · simp [Desingularization.FunctorialResolution.BigCellCharts.subst_zero_of_hasSubst hw']
  · simp [MvPowerSeries.subst_X hw']

lemma subst_X_subst_X {σ τ ρ' : Type} [Finite σ] [Finite τ] (f : σ → τ) (g : τ → ρ') (F : MvPowerSeries σ k) :
    subst (fun m => (X (g m) : MvPowerSeries ρ' k)) (subst (fun m => (X (f m) : MvPowerSeries τ k)) F) =
      subst (fun m => (X (g (f m)) : MvPowerSeries ρ' k)) F := by
  show subst (X ∘ g) (subst (X ∘ f) F) = subst (X ∘ (g ∘ f)) F
  rw [← MvPowerSeries.rename_eq_subst, ← MvPowerSeries.rename_eq_subst, ← MvPowerSeries.rename_eq_subst,
    MvPowerSeries.rename_rename]

lemma constantCoeff_gammaMatrix (ρ : LinearRepresentationData k r L) (l m : Fin L) : constantCoeff (representationSeries k r L ρ l m) = if l = m then 1 else 0 := by
  unfold representationSeries
  rw [map_mul, map_pow, constantCoeff_evalAtCell, matrixCoordinates_one,
    Desingularization.Functorial.FractionEvaluation.map_ring_inverse _ isUnit_determinantSeries,
    constantCoeff_determinantSeries, Ring.inverse_one, one_pow, mul_one]
  exact ρ.eval_identity l m

variable (hA : IsRationalAction ρ α)

private lemma constantCoeff_inclusionVar_eq_zero {σ τ : Type} (ι : τ → σ) (i : σ) :
    constantCoeff (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i) = 0 := by
  unfold Desingularization.Functorial.FormalGroupActions.inclusionVar
  split_ifs <;> simp

private lemma constantCoeff_subst_of_constantCoeff_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ k}
    (ha : ∀ s, constantCoeff (a s) = 0) (F : MvPowerSeries σ k) :
    constantCoeff (subst a F) = constantCoeff F := by
  have hs := hasSubst_of_constantCoeff_zero ha
  have h1 : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  conv_lhs => rw [h1]
  rw [subst_add hs, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero hs ha (by simp), add_zero]

private lemma subst_subst_X_eq {σ τ ρ' : Type} [Finite σ] [Finite τ] (f : σ → τ)
    {a : τ → MvPowerSeries ρ' k} (ha : ∀ t, constantCoeff (a t) = 0) (F : MvPowerSeries σ k) :
    subst a (subst (fun m => (X (f m) : MvPowerSeries τ k)) F) = subst (fun m => a (f m)) F := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _))
    (hasSubst_of_constantCoeff_zero ha)]
  congr 1
  funext m
  rw [subst_X (hasSubst_of_constantCoeff_zero ha)]

private lemma subst_zero_series {σ τ : Type} (a : σ → MvPowerSeries τ k) :
    subst a (0 : MvPowerSeries σ k) = 0 := by
  rw [show (0 : MvPowerSeries σ k) = C 0 by simp, subst_C]
  simp

private lemma subst_X_of_X {σ τ : Type} [Finite σ] (f : σ → τ) (s : σ) :
    subst (fun m => (X (f m) : MvPowerSeries τ k)) (X s : MvPowerSeries σ k) = X (f s) :=
  subst_X (hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)) s

theorem commutes_translation {p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} (ι : Fin p.N → CellPosition r)
    (hp : ∀ f, p.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction (Sum.inl ∘ ι) f) :
    _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) p (_root_.Desingularization.Functorial.BigCellPresentations.translationPart hA) := by
  classical
  set U : Fin L → Fin L → MvPowerSeries (Fin p.N) k := fun l m =>
    subst (fun q => Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι q)
      (representationSeries k r L ρ l m) with hUdef
  have hU : ∀ l m, constantCoeff (U l m) = if l = m then 1 else 0 := fun l m => by
    rw [hUdef, constantCoeff_subst_of_constantCoeff_zero (constantCoeff_inclusionVar_eq_zero ι),
      constantCoeff_gammaMatrix]
  obtain ⟨h1, h2⟩ := Desingularization.Functorial.Commutation.matrixLinearForm_spec U hU
  have hγ : ∀ l, constantCoeff (Desingularization.Functorial.Commutation.matrixLinearForm U l) = 0 := fun l => by
    have := h2 l 0 (by simp)
    simpa using this
  have hE : ∀ v : Fin p.N ⊕ Fin L,
      constantCoeff (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin p.N ⊕ Fin L) k))
        (Desingularization.Functorial.Commutation.matrixLinearForm U) v) = 0 := by
    intro v; cases v <;> simp [hγ]
  have hz : ∀ l', Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl ∘ ι)
      (Sum.inr l' : GroupCoordinate r L) = 0 := fun l' => incl_of_not_mem_range (fun j => by simp)
  have hci := constantCoeff_inclusionVar_eq_zero (k := k) ι
  have hnorm : ∀ i : GroupCoordinate r L,
      subst (fun m => (X m.swap : MvPowerSeries (Fin p.N ⊕ Fin L) k))
        (mulPair (formalGroupLaw k r L ρ)
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl ∘ ι)) i) =
      subst (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin p.N ⊕ Fin L) k))
          (Desingularization.Functorial.Commutation.matrixLinearForm U))
        (mulPair (formalGroupLaw k r L ρ)
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl ∘ ι))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L)) i) := by
    intro i
    obtain c | l := i
    · unfold mulPair
      have key : ∀ {τ : Type} [Finite τ] (b : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries τ k),
          (∀ v, constantCoeff (b v) = 0) →
          subst b ((formalGroupLaw k r L ρ).mul (Sum.inl c)) =
            subst (Sum.elim (fun q => b (Sum.inl (Sum.inl q))) (fun q => b (Sum.inr (Sum.inl q))))
              (formalLaw (k := k) (cellLetters r) c) := by
        intro τ _ b hb
        show subst b (subst _ _) = _
        rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (a := Sum.elim
            (fun q => (X (Sum.inl (Sum.inl q)) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k))
            (fun q => X (Sum.inr (Sum.inl q)))) (fun s => by cases s <;> simp))
          (hasSubst_of_constantCoeff_zero hb)]
        congr 1
        funext s
        cases s <;> simp [subst_X (hasSubst_of_constantCoeff_zero hb)]
      rw [key _ (fun v => by cases v <;> exact constantCoeff_subst_X (constantCoeff_inclusionVar_eq_zero _) _ _),
        key _ (fun v => by cases v <;> exact constantCoeff_subst_X (constantCoeff_inclusionVar_eq_zero _) _ _)]
      simp only [Sum.elim_inl, Sum.elim_inr, incl_inr_inl, incl_comp Sum.inl_injective, subst_zero_series]
      rw [groupLaw_elim_zero_left (constantCoeff_subst_X hci Sum.inr) c,
        groupLaw_elim_zero_right (constantCoeff_subst_X hci Sum.inl) c,
        Desingularization.Functorial.Commutation.subst_X_subst_X, subst_subst_X_eq Sum.inl hE]
      simp
    · unfold mulPair
      have hbL : ∀ v : GroupCoordinate r L ⊕ GroupCoordinate r L, constantCoeff ((Sum.elim
          (fun j => subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin L ⊕ Fin p.N) k))
            (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) Sum.inr j))
          (fun j => subst (fun m => X (Sum.inr m))
            (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl ∘ ι) j))) v) = 0 :=
        fun v => by cases v <;> exact constantCoeff_subst_X (constantCoeff_inclusionVar_eq_zero _) _ _
      have hbR : ∀ v : GroupCoordinate r L ⊕ GroupCoordinate r L, constantCoeff ((Sum.elim
          (fun j => subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin p.N ⊕ Fin L) k))
            (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inl ∘ ι) j))
          (fun j => subst (fun m => X (Sum.inr m))
            (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) Sum.inr j))) v) = 0 :=
        fun v => by cases v <;> exact constantCoeff_subst_X (constantCoeff_inclusionVar_eq_zero _) _ _
      show subst _ (subst _ (groupLaw ρ (Sum.inr l))) = subst _ (subst _ (groupLaw ρ (Sum.inr l)))
      rw [subst_groupLaw_translation ρ hbL l, subst_groupLaw_translation ρ hbR l]
      simp only [Sum.elim_inl, Sum.elim_inr, incl_inr_inl, incl_comp Sum.inl_injective, hz,
        incl_self Sum.inr_injective, subst_zero_series, subst_X_of_X, zero_add, mul_zero,
        Finset.sum_const_zero, add_zero]
      have hsw : HasSubst (fun m : Fin L ⊕ Fin p.N => (X m.swap : MvPowerSeries (Fin p.N ⊕ Fin L) k)) :=
        hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
      rw [subst_X (hasSubst_of_constantCoeff_zero hE), Sum.elim_inr, ← coe_substAlgHom hsw, map_sum]
      unfold Desingularization.Functorial.Commutation.matrixLinearForm
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [map_mul, coe_substAlgHom, subst_X hsw, Sum.swap_inl]
      simp only [hUdef]
      congr 1
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_subst_X hci Sum.inr)) hsw,
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hci)
          (hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _))]
      congr 1
      funext q
      rw [Desingularization.Functorial.Commutation.subst_X_subst_X]
      simp
  exact commute_of_normal (formalGroupLaw k r L ρ) (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA)
    (p := p) (q := _root_.Desingularization.Functorial.BigCellPresentations.translationPart hA)
    (Sum.inl ∘ ι) (Sum.inr : Fin L → GroupCoordinate r L) hp (fun f => translationPart_apply_expansion hA f)
    (Desingularization.Functorial.Commutation.matrixLinearForm U) h1 h2 hnorm

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma letterMatrix_subst {N : ℕ} {τ : Type} (ι : Fin N → CellPosition r) (S : Finset (Fin (r + 2) × Fin (r + 2)))
    (hS : ∀ q : CellPosition r, q.1 ∈ S ↔ ∃ j, ι j = q) {w : Fin N → MvPowerSeries τ k} (hw : ∀ j, constantCoeff (w j) = 0) :
    positionMatrix k r (fun q => subst w (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι q)) = mask S (positionMatrix k r (fun q => subst w (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι q))) := by
  have hw' : HasSubst w := MvPowerSeries.hasSubst_of_constantCoeff_zero hw
  ext i j
  simp only [positionMatrix, mask, Matrix.of_apply]
  split_ifs with h1 h2
  · rfl
  · rw [incl_of_not_mem_range, Desingularization.FunctorialResolution.BigCellCharts.subst_zero_of_hasSubst hw']
    intro j' hj'
    exact h2 ((hS _).2 ⟨j', hj'⟩)
  · rfl
  · rfl

lemma letterMatrix_map {τ τ' : Type} [Finite τ] (w : CellPosition r → MvPowerSeries τ k) {e : τ → MvPowerSeries τ' k}
    (he : ∀ s, constantCoeff (e s) = 0) :
    (positionMatrix k r w).map (subst e) = positionMatrix k r (fun q => subst e (w q)) := by
  have he' : HasSubst e := MvPowerSeries.hasSubst_of_constantCoeff_zero he
  refine Matrix.ext fun i j => ?_
  simp only [positionMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · rfl
  · exact Desingularization.FunctorialResolution.BigCellCharts.subst_zero_of_hasSubst he'

noncomputable def torusRatio {N : ℕ} (β : Fin N → CellPosition r) (j : Fin N) : MvPowerSeries (Fin (r + 2)) k :=
  (1 + X (β j).1.1) * (1 + X (β j).1.2)⁻¹

noncomputable def torusRatioMatrix {N : ℕ} (β : Fin N → CellPosition r) (l j : Fin N) : MvPowerSeries (Fin (r + 2)) k :=
  if l = j then Desingularization.Functorial.Commutation.torusRatio (k := k) β l else 0

lemma constantCoeff_torusRatioMatrix {N : ℕ} (β : Fin N → CellPosition r) (l j : Fin N) :
    constantCoeff (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β l j) = if l = j then 1 else 0 := by
  unfold Desingularization.Functorial.Commutation.torusRatioMatrix
    Desingularization.Functorial.Commutation.torusRatio
  split_ifs <;> simp [MvPowerSeries.constantCoeff_inv]

lemma matrixLinearForm_torusRatioMatrix {N : ℕ} (β : Fin N → CellPosition r) (j : Fin N) :
    Desingularization.Functorial.Commutation.matrixLinearForm (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β) j = subst (fun s => (X (Sum.inl s) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) (Desingularization.Functorial.Commutation.torusRatio (k := k) β j) *
      X (Sum.inr j) := by
  unfold Desingularization.Functorial.Commutation.matrixLinearForm
  rw [Finset.sum_eq_single j]
  · simp [Desingularization.Functorial.Commutation.torusRatioMatrix]
  · intro b _ hb
    have h0 : Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β j b = 0 := by
      simp [Desingularization.Functorial.Commutation.torusRatioMatrix, Ne.symm hb]
    have hX : HasSubst (fun s : Fin (r + 2) => (X (Sum.inl s) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) :=
      MvPowerSeries.HasSubst.X_comp Sum.inl
    rw [h0, Desingularization.FunctorialResolution.BigCellCharts.subst_zero_of_hasSubst hX, zero_mul]
  · simp

private lemma constantCoeff_inclusionVar_zero {σ τ : Type} (ι : τ → σ) (q : σ) :
    constantCoeff (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι q) = 0 := by
  unfold Desingularization.Functorial.FormalGroupActions.inclusionVar
  split_ifs <;> simp

private lemma subst_zero_series_of_hasSubst {σ τ : Type} {a : σ → MvPowerSeries τ k} (ha : HasSubst a) :
    subst a (0 : MvPowerSeries σ k) = 0 := by
  rw [← coe_substAlgHom ha, map_zero]

private lemma positionMatrix_diagonal_subst {τ : Type} [Finite τ] :
    positionMatrix k r (fun q => subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ τ) k))
      (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) q)) =
      Matrix.diagonal (fun a => X (Sum.inl a)) := by
  have ha : HasSubst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ τ) k)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
  ext a b
  unfold positionMatrix
  simp only [Matrix.of_apply]
  split_ifs with h
  · by_cases hab : a = b
    · subst hab
      have hq : (⟨(a, a), h⟩ : CellPosition r) = _root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r a := rfl
      rw [hq, incl_self diagonalPosition_injective, subst_X ha, Matrix.diagonal_apply_eq]
    · rw [incl_of_not_mem_range, subst_zero_series_of_hasSubst ha, Matrix.diagonal_apply_ne _ hab]
      intro j hj
      have := congrArg (fun q : CellPosition r => (q.1 : Fin (r + 2) × Fin (r + 2))) hj
      simp only [_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition] at this
      exact hab ((Prod.ext_iff.mp this).1.symm.trans (Prod.ext_iff.mp this).2)
  · have hab : a ≠ b := by
      rintro rfl
      exact h ((mem_support_cellLetters r a a).mpr (Or.inl rfl))
    rw [Matrix.diagonal_apply_ne _ hab]

private lemma chartProduct_eq_of_cellChart_mul_eq {σ : Type} {x y x' y' : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries σ k)}
    (hx : EntriesOrderAtLeast 1 x) (hy : EntriesOrderAtLeast 1 y) (hx' : EntriesOrderAtLeast 1 x') (hy' : EntriesOrderAtLeast 1 y')
    (h : cellChart (cellLetters r) x * cellChart (cellLetters r) y = cellChart (cellLetters r) x' * cellChart (cellLetters r) y') :
    chartProduct (cellLetters r) x y = chartProduct (cellLetters r) x' y' := by
  have hL := isClosedDisjointFamily_cellLetters r
  obtain ⟨⟨h1, h2⟩, h3⟩ := chartProduct_spec (cellLetters r) hL hx' hy'
  exact chartProduct_eq (cellLetters r) hL hx hy h1 h2 (by rw [h3, h])

private lemma subst_one_series {σ τ : Type} {a : σ → MvPowerSeries τ k} (ha : HasSubst a) :
    subst a (1 : MvPowerSeries σ k) = 1 := by
  rw [← coe_substAlgHom ha, map_one]

private lemma subst_formalLaw_eq_of_chartProduct_eq {τ : Type} {w1 w2 w1' w2' : CellPosition r → MvPowerSeries τ k}
    (h1 : ∀ p, constantCoeff (w1 p) = 0) (h2 : ∀ p, constantCoeff (w2 p) = 0)
    (h1' : ∀ p, constantCoeff (w1' p) = 0) (h2' : ∀ p, constantCoeff (w2' p) = 0)
    (h : chartProduct (cellLetters r) (positionMatrix k r w2) (positionMatrix k r w1) =
      chartProduct (cellLetters r) (positionMatrix k r w2') (positionMatrix k r w1')) (i : CellPosition r) :
    subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) i) =
      subst (Sum.elim w1' w2') (formalLaw (k := k) (cellLetters r) i) := by
  have e1 := letterMatrix_apply (k := k) (fun p => subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) p)) i
  have e2 := letterMatrix_apply (k := k) (fun p => subst (Sum.elim w1' w2') (formalLaw (k := k) (cellLetters r) p)) i
  rw [positionMatrix_formalLaw h1 h2] at e1
  rw [positionMatrix_formalLaw h1' h2'] at e2
  rw [h] at e1
  exact e1.symm.trans e2

private lemma torus_letter_chartProduct_comm {N : ℕ} (β : Fin N → CellPosition r) (hβ : Function.Injective β)
    (S : Finset (Fin (r + 2) × Fin (r + 2))) (hS : ∀ q : CellPosition r, q.1 ∈ S ↔ ∃ j, β j = q) (hSL : S ∈ cellLetters r) :
    chartProduct (cellLetters r)
        (positionMatrix k r (fun q => subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) q)))
        (positionMatrix k r (fun q => subst (fun m => (X (Sum.inr m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β q))) =
      chartProduct (cellLetters r)
        (positionMatrix k r (fun q => subst (Desingularization.Functorial.Commutation.matrixLinearForm
          (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β q)))
        (positionMatrix k r (fun q => subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) q))) := by
  classical
  have hL := isClosedDisjointFamily_cellLetters r
  have hinl : HasSubst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
  have hinr : HasSubst (fun m => (X (Sum.inr m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
  have hγ0 : ∀ j, constantCoeff (Desingularization.Functorial.Commutation.matrixLinearForm
      (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β) j) = 0 := by
    intro j
    rw [matrixLinearForm_torusRatioMatrix, map_mul, constantCoeff_X, mul_zero]
  have hγ : HasSubst (Desingularization.Functorial.Commutation.matrixLinearForm
      (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β)) :=
    hasSubst_of_constantCoeff_zero hγ0
  have cD : ∀ q, constantCoeff (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
      (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) q)) = 0 :=
    fun q => constantCoeff_subst_X (constantCoeff_inclusionVar_zero _) Sum.inl q
  have cE : ∀ q, constantCoeff (subst (fun m => (X (Sum.inr m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
      (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β q)) = 0 :=
    fun q => constantCoeff_subst_X (constantCoeff_inclusionVar_zero _) Sum.inr q
  have cE' : ∀ q, constantCoeff (subst (Desingularization.Functorial.Commutation.matrixLinearForm
      (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β))
      (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β q)) = 0 :=
    fun q => constantCoeff_subst_eq_zero hγ hγ0 (constantCoeff_inclusionVar_zero _ _)
  apply chartProduct_eq_of_cellChart_mul_eq (entriesOrderAtLeast_positionMatrix cD) (entriesOrderAtLeast_positionMatrix cE)
    (entriesOrderAtLeast_positionMatrix cE') (entriesOrderAtLeast_positionMatrix cD)
  rw [cellChart_of_mask_eq _ hL diagonalSet_mem_letters _
      (letterMatrix_subst (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) (diagonalPositions (r + 2))
        mem_diagonalSet_iff (fun _ => constantCoeff_X _)).symm,
    cellChart_of_mask_eq _ hL hSL _ (letterMatrix_subst (k := k) β S hS (fun _ => constantCoeff_X _)).symm,
    cellChart_of_mask_eq _ hL hSL _ (letterMatrix_subst (k := k) β S hS hγ0).symm,
    positionMatrix_diagonal_subst]
  have hd : (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) +
      Matrix.diagonal (fun a => X (Sum.inl a)) = Matrix.diagonal (fun a => 1 + X (Sum.inl a)) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_add]
  rw [hd, mul_add, add_mul, mul_one, one_mul]
  congr 1
  refine Matrix.ext fun a b => ?_
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold positionMatrix
  simp only [Matrix.of_apply]
  split_ifs with h
  · by_cases hq : ∃ j, β j = ⟨(a, b), h⟩
    · obtain ⟨j, hj⟩ := hq
      have hab : (β j).1 = (a, b) := by rw [hj]
      rw [← hj, incl_self hβ, subst_X hinr, subst_X hγ, matrixLinearForm_torusRatioMatrix]
      unfold Desingularization.Functorial.Commutation.torusRatio
      rw [subst_mul hinl, subst_add hinl, subst_X hinl, subst_one_series hinl, hab]
      have hu : subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
          ((1 + X b : MvPowerSeries (Fin (r + 2)) k)⁻¹) * (1 + X (Sum.inl b)) = 1 := by
        have e : (1 + X (Sum.inl b) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k) =
            subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) (1 + X b : MvPowerSeries (Fin (r + 2)) k) := by
          rw [subst_add hinl, subst_one_series hinl, subst_X hinl]
        rw [e, ← subst_mul hinl, MvPowerSeries.inv_mul_cancel _ (by simp), subst_one_series hinl]
      dsimp only
      linear_combination ((-(1 + X (Sum.inl a)) * X (Sum.inr j) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) * hu
    · rw [incl_of_not_mem_range (fun j hj => hq ⟨j, hj⟩), subst_zero_series_of_hasSubst hinr, subst_zero_series_of_hasSubst hγ, mul_zero, zero_mul]
  · simp

theorem torus_normalizes {N : ℕ} (β : Fin N → CellPosition r) (hβ : Function.Injective β) (S : Finset (Fin (r + 2) × Fin (r + 2)))
    (hS : ∀ q : CellPosition r, q.1 ∈ S ↔ ∃ j, β j = q) (hSL : S ∈ cellLetters r) (i : CellPosition r) :
    subst (fun m => X (Sum.swap m)) (Desingularization.Functorial.FormalGroupActions.mulPair (cellFormalGroupLaw k r) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r)) i) =
      subst (Sum.elim (fun m => X (Sum.inl m)) (Desingularization.Functorial.Commutation.matrixLinearForm (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β)))
        (Desingularization.Functorial.FormalGroupActions.mulPair (cellFormalGroupLaw k r) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r)) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β) i) := by
  classical
  have hL := isClosedDisjointFamily_cellLetters r
  have hinl : HasSubst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
  have hinr : HasSubst (fun m => (X (Sum.inr m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
  have hγ0 : ∀ j, constantCoeff (Desingularization.Functorial.Commutation.matrixLinearForm
      (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β) j) = 0 := by
    intro j
    rw [matrixLinearForm_torusRatioMatrix, map_mul, constantCoeff_X, mul_zero]
  have hγ : HasSubst (Desingularization.Functorial.Commutation.matrixLinearForm
      (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β)) :=
    hasSubst_of_constantCoeff_zero hγ0
  have cD : ∀ q, constantCoeff (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
      (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) q)) = 0 :=
    fun q => constantCoeff_subst_X (constantCoeff_inclusionVar_zero _) Sum.inl q
  have cE : ∀ q, constantCoeff (subst (fun m => (X (Sum.inr m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
      (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β q)) = 0 :=
    fun q => constantCoeff_subst_X (constantCoeff_inclusionVar_zero _) Sum.inr q
  have cE' : ∀ q, constantCoeff (subst (Desingularization.Functorial.Commutation.matrixLinearForm
      (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β))
      (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β q)) = 0 :=
    fun q => constantCoeff_subst_eq_zero hγ hγ0 (constantCoeff_inclusionVar_zero _ _)
  have hLHS : subst (fun m => X (Sum.swap m)) (Desingularization.Functorial.FormalGroupActions.mulPair (cellFormalGroupLaw k r)
      (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β)
      (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r)) i) =
      subst (Sum.elim (fun q => subst (fun m => (X (Sum.inr m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
        (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β q))
        (fun q => subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
        (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) q)))
        (formalLaw (k := k) (cellLetters r) i) := by
    unfold Desingularization.Functorial.FormalGroupActions.mulPair
    have hA : HasSubst (Sum.elim
        (fun j => subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin N ⊕ Fin (r + 2)) k))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β j))
        (fun j => subst (fun m => (X (Sum.inr m) : MvPowerSeries (Fin N ⊕ Fin (r + 2)) k))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) j))) :=
      hasSubst_of_constantCoeff_zero (by
        rintro (j | j)
        · exact constantCoeff_subst_X (constantCoeff_inclusionVar_zero _) _ j
        · exact constantCoeff_subst_X (constantCoeff_inclusionVar_zero _) _ j)
    have hB : HasSubst (fun m : Fin N ⊕ Fin (r + 2) => (X (Sum.swap m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k)) :=
      hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
    rw [subst_comp_subst_apply hA hB]
    congr 1
    funext s
    rcases s with j | j
    · simp only [Sum.elim_inl]
      rw [subst_X_subst_X]
      rfl
    · simp only [Sum.elim_inr]
      rw [subst_X_subst_X]
      rfl
  have hc : HasSubst (Sum.elim (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
      (Desingularization.Functorial.Commutation.matrixLinearForm (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β))) :=
    hasSubst_of_constantCoeff_zero (by
      rintro (j | j)
      · exact constantCoeff_X _
      · exact hγ0 j)
  have hRHS : subst (Sum.elim (fun m => X (Sum.inl m)) (Desingularization.Functorial.Commutation.matrixLinearForm
      (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β)))
      (Desingularization.Functorial.FormalGroupActions.mulPair (cellFormalGroupLaw k r)
        (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r))
        (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β) i) =
      subst (Sum.elim (fun q => subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
        (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) q))
        (fun q => subst (Desingularization.Functorial.Commutation.matrixLinearForm
          (Desingularization.Functorial.Commutation.torusRatioMatrix (k := k) β))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β q)))
        (formalLaw (k := k) (cellLetters r) i) := by
    unfold Desingularization.Functorial.FormalGroupActions.mulPair
    have hA : HasSubst (Sum.elim
        (fun j => subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (_root_.Desingularization.Functorial.BigCellPresentations.diagonalPosition r) j))
        (fun j => subst (fun m => (X (Sum.inr m) : MvPowerSeries (Fin (r + 2) ⊕ Fin N) k))
          (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) β j))) :=
      hasSubst_of_constantCoeff_zero (by
        rintro (j | j)
        · exact cD j
        · exact cE j)
    rw [subst_comp_subst_apply hA hc]
    congr 1
    funext s
    rcases s with j | j
    · simp only [Sum.elim_inl]
      rw [subst_comp_subst_apply hinl hc]
      congr 1
      funext m
      rw [subst_X hc]
      rfl
    · simp only [Sum.elim_inr]
      rw [subst_comp_subst_apply hinr hc]
      congr 1
      funext m
      rw [subst_X hc]
      rfl
  rw [hLHS, hRHS]
  exact subst_formalLaw_eq_of_chartProduct_eq cE cD cD cE' (torus_letter_chartProduct_comm β hβ S hS hSL) i

end

section

variable {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hA : IsRationalAction ρ α)

theorem torus_commutes {q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} (β : Fin q.N → CellPosition r) (hβ : Function.Injective β)
    (S : Finset (Fin (r + 2) × Fin (r + 2))) (hS : ∀ q' : CellPosition r, q'.1 ∈ S ↔ ∃ j, β j = q') (hSL : S ∈ cellLetters r)
    (hq : ∀ f, q.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (_root_.Desingularization.Functorial.BigCellPresentations.cellAction hA).coaction β f) :
    _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA) q := by
  obtain ⟨h1, h2⟩ := matrixLinearForm_spec (torusRatioMatrix (k := k) β) (constantCoeff_torusRatioMatrix β)
  exact commute_of_normal (cellFormalGroupLaw k r) (cellAction hA) (p := torusPart hA) (q := q)
    (diagonalPosition r) β (torusPart_apply hA) hq _ h1 h2 (torus_normalizes β hβ S hS hSL)

theorem torus_commutes_lower (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) :
    _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA) (_root_.Desingularization.Functorial.BigCellPresentations.lowerPart hA m hm) := by
  exact torus_commutes hA (lowerPosition r m hm) (lowerPosition_injective m hm) (rowBelowDiagonal m)
    (mem_lowerSet_iff m hm) (lowerSet_mem_letters (mem_middleIndices hm))
    (fun f => restrictedPresentation_apply _ _ _ _ _ f)

theorem torus_commutes_upper (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) :
    _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA) (_root_.Desingularization.Functorial.BigCellPresentations.upperPart hA m hm) := by
  exact torus_commutes hA (upperPosition r m hm) (upperPosition_injective m hm) (columnAboveDiagonal m)
    (mem_upperSet_iff m hm) (upperSet_mem_letters (mem_middleIndices hm))
    (fun f => restrictedPresentation_apply _ _ _ _ _ f)

theorem torus_commutes_translation : _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA) (_root_.Desingularization.Functorial.BigCellPresentations.translationPart hA) := by
  exact commutes_translation hA (p := torusPart hA) (diagonalPosition r) (torusPart_apply_expansion hA)

theorem lower_commutes_translation (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) :
    _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) (_root_.Desingularization.Functorial.BigCellPresentations.lowerPart hA m hm) (_root_.Desingularization.Functorial.BigCellPresentations.translationPart hA) := by
  exact commutes_translation hA (p := lowerPart hA m hm) (lowerPosition r m hm) (lowerPart_apply_expansion hA m hm)

theorem upper_commutes_translation (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) :
    _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) (_root_.Desingularization.Functorial.BigCellPresentations.upperPart hA m hm) (_root_.Desingularization.Functorial.BigCellPresentations.translationPart hA) := by
  exact commutes_translation hA (p := upperPart hA m hm) (upperPosition r m hm) (upperPart_apply_expansion hA m hm)

theorem torus_commutes_all : ∀ q ∈ _root_.Desingularization.Functorial.BigCellPresentations.blockParts hA ++ _root_.Desingularization.Functorial.BigCellPresentations.laterParts hA, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) (_root_.Desingularization.Functorial.BigCellPresentations.torusPart hA) q := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨m, hm, rfl | rfl⟩ := mem_blockParts hA hq
    · exact torus_commutes_lower hA m hm
    · exact torus_commutes_upper hA m hm
  · have hq' : q = translationPart hA := by simpa [laterParts] using hq
    subst hq'
    exact torus_commutes_translation hA

theorem blocks_commute_translation : ∀ q ∈ _root_.Desingularization.Functorial.BigCellPresentations.blockParts hA, ∀ q' ∈ _root_.Desingularization.Functorial.BigCellPresentations.laterParts hA, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) q q' := by
  intro q hq q' hq'
  have hq'' : q' = translationPart hA := by simpa [laterParts] using hq'
  subst hq''
  obtain ⟨m, hm, rfl | rfl⟩ := mem_blockParts hA hq
  · exact lower_commutes_translation hA m hm
  · exact upper_commutes_translation hA m hm

theorem translation_pairwise_commute : (_root_.Desingularization.Functorial.BigCellPresentations.laterParts hA).Pairwise (_root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K)) := by
  simp [laterParts]

end

end Desingularization.Functorial.Commutation
