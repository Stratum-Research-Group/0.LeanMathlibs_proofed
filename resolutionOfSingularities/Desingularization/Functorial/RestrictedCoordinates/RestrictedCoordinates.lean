import Desingularization.Functorial.BigCellPresentations.BigCellPresentations
import Desingularization.FunctorialResolution.AlgebraicityOfCharts.AlgebraicityOfCharts
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open MvPowerSeries

universe u

namespace Desingularization.Functorial.RestrictedCoordinates

open Desingularization.SemistableReduction.BallPresentations Desingularization.Functorial.FormalGroupActions Desingularization.FunctorialResolution.BigCellCharts Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.VectorExtensionFormalGroup Desingularization.Functorial.TaylorExpansion Desingularization.SemistableReduction.BallFamilies.FlattenSeries
  Desingularization.Functorial.FractionEvaluation Desingularization.Functorial.BigCellPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

theorem expansion_mul_localExpansion (hA : IsRationalAction ρ α) (f : K) (P Q : MvPolynomial (Coordinate r L) K)
    (h : α f * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P) :
    Desingularization.Functorial.TaylorExpansion.expansion k K r L hA f * Desingularization.Functorial.TaylorExpansion.localExpansion k K r L Q = Desingularization.Functorial.TaylorExpansion.localExpansion k K r L P := by
  obtain ⟨a, s, hs, has⟩ := Desingularization.Functorial.TaylorExpansion.isEvaluable_action hA f
  rw [Desingularization.Functorial.TaylorExpansion.expansion_apply,
    Desingularization.Functorial.FractionEvaluation.evalFraction_eq _ ⟨hs, has⟩]
  have hkey : a * Q = P * s := by
    apply IsFractionRing.injective (MvPolynomial (Coordinate r L) K) (FractionRing (MvPolynomial (Coordinate r L) K))
    rw [map_mul, map_mul]
    linear_combination (algebraMap (MvPolynomial (Coordinate r L) K) (FractionRing (MvPolynomial (Coordinate r L) K)) s) * h -
      (algebraMap (MvPolynomial (Coordinate r L) K) (FractionRing (MvPolynomial (Coordinate r L) K)) Q) * has
  have hev := congrArg (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L) hkey
  rw [map_mul, map_mul] at hev
  obtain ⟨v, hv⟩ := hs
  rw [← hv] at hev ⊢
  rw [Ring.inverse_unit, mul_right_comm, hev, mul_assoc, Units.mul_inv, mul_one]

private lemma subst_localExpansion_eq_evalPowerSeries {N : ℕ} {a : GroupCoordinate r L → MvPowerSeries (Fin N) K} (ha : HasSubst a)
    (cc : Coordinate r L → MvPolynomial (Fin N) k)
    (hcc : ∀ x, subst a (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) = MvPowerSeries.map (algebraMap k K) (cc x : MvPowerSeries (Fin N) k))
    (P : MvPolynomial (Coordinate r L) K) :
    subst a (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L P) = Desingularization.FunctorialResolution.AlgebraicityOfCharts.evalPowerSeries cc P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [Desingularization.Functorial.TaylorExpansion.localExpansion, MvPolynomial.eval₂Hom_C, MvPowerSeries.subst_C,
      Desingularization.FunctorialResolution.AlgebraicityOfCharts.evalPowerSeries, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
  | add p q hp hq => rw [map_add, subst_add ha, hp, hq, map_add]
  | mul_X p x hp =>
    rw [map_mul, subst_mul ha, hp, map_mul]
    congr 1
    rw [Desingularization.Functorial.TaylorExpansion.localExpansion, MvPolynomial.eval₂Hom_X', hcc,
      Desingularization.FunctorialResolution.AlgebraicityOfCharts.evalPowerSeries, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, Desingularization.FunctorialResolution.AlgebraicityOfCharts.mvPowerSeries_map_coe]

theorem isRestriction_of (hA : IsRationalAction ρ α) (q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (ι : Fin q.N → GroupCoordinate r L)
    (hq : ∀ f, q.τ f = Desingularization.Functorial.FormalGroupActions.restrictCoaction (Desingularization.Functorial.TaylorExpansion.formalAction k K r L hA).coaction ι f)
    (cc : Coordinate r L → MvPolynomial (Fin q.N) k) (hcc0 : ∀ x, MvPolynomial.constantCoeff (cc x) = identityValue x)
    (hcc : ∀ x, subst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) =
      MvPowerSeries.map (algebraMap k K) (cc x : MvPowerSeries (Fin q.N) k)) :
    Desingularization.FunctorialResolution.AlgebraicityOfCharts.IsRestrictionOfAction α q cc := by
  unfold Desingularization.FunctorialResolution.AlgebraicityOfCharts.IsRestrictionOfAction
  refine ⟨hcc0, fun f P Q h => ?_⟩
  have ha : HasSubst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι i)) :=
    hasSubst_of_constantCoeff_zero (fun i => constantCoeff_map_eq_zero (constantCoeff_inclusionVar ι i))
  rw [hq f, Desingularization.Functorial.FormalGroupActions.restrictCoaction,
    ← subst_localExpansion_eq_evalPowerSeries ha cc hcc Q, ← subst_localExpansion_eq_evalPowerSeries ha cc hcc P,
    ← subst_mul ha, ← expansion_mul_localExpansion hA f P Q h]
  rfl

section

open Classical in
noncomputable def inclusionVariable {σ : Type} {N : ℕ} (ι : Fin N → σ) (q : σ) : MvPolynomial (Fin N) k :=
  if h : ∃ j, ι j = q then MvPolynomial.X h.choose else 0

lemma coe_inclusionVariable {σ : Type} {N : ℕ} (ι : Fin N → σ) (q : σ) :
    ((Desingularization.Functorial.RestrictedCoordinates.inclusionVariable (k := k) ι q : MvPolynomial (Fin N) k) : MvPowerSeries (Fin N) k) = Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι q := by
  by_cases h : ∃ j, ι j = q
  · simp only [Desingularization.Functorial.RestrictedCoordinates.inclusionVariable,
      Desingularization.Functorial.FormalGroupActions.inclusionVar, dif_pos h, MvPolynomial.coe_X]
  · simp only [Desingularization.Functorial.RestrictedCoordinates.inclusionVariable,
      Desingularization.Functorial.FormalGroupActions.inclusionVar, dif_neg h, MvPolynomial.coe_zero]

noncomputable def cellMatrix {N : ℕ} (ι : Fin N → CellPosition r) : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPolynomial (Fin N) k) :=
  Matrix.of fun i j => if h : (i, j) ∈ support (cellLetters r) then Desingularization.Functorial.RestrictedCoordinates.inclusionVariable (k := k) ι ⟨(i, j), h⟩ else 0

noncomputable def cellCoordinates {N : ℕ} (ι : Fin N → CellPosition r) : Coordinate r L → MvPolynomial (Fin N) k :=
  matrixCoordinates r L (1 + Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k) ι)

noncomputable def translationCoordinates : Coordinate r L → MvPolynomial (Fin L) k
  | .translation l => MvPolynomial.X l
  | x => MvPolynomial.C (identityValue x)

lemma cellMatrix_map_coe {N : ℕ} (ι : Fin N → CellPosition r) :
    (Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k) ι).map (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin N) (R := k)) = positionMatrix k r (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Desingularization.Functorial.RestrictedCoordinates.cellMatrix, positionMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    exact Desingularization.Functorial.RestrictedCoordinates.coe_inclusionVariable (k := k) ι _
  · exact map_zero _

private lemma constantCoeff_inclusionVariable {σ : Type} {N : ℕ} (ι : Fin N → σ) (q : σ) :
    MvPolynomial.constantCoeff (Desingularization.Functorial.RestrictedCoordinates.inclusionVariable (k := k) ι q) = 0 := by
  unfold Desingularization.Functorial.RestrictedCoordinates.inclusionVariable
  split_ifs
  · exact MvPolynomial.constantCoeff_X _ _
  · exact map_zero _

lemma cellMatrix_map_constantCoeff {N : ℕ} (ι : Fin N → CellPosition r) :
    (1 + Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k) ι).map (MvPolynomial.constantCoeff (σ := Fin N) (R := k)) = 1 := by
  ext i j
  rw [Matrix.map_apply, Matrix.add_apply, map_add]
  have h0 : MvPolynomial.constantCoeff (Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k) ι i j) = 0 := by
    simp only [Desingularization.Functorial.RestrictedCoordinates.cellMatrix, Matrix.of_apply]
    split_ifs
    · exact constantCoeff_inclusionVariable ι _
    · exact map_zero _
  rw [h0, add_zero, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

lemma constantCoeff_cellCoordinates {N : ℕ} (ι : Fin N → CellPosition r) (x : Coordinate r L) :
    MvPolynomial.constantCoeff (Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) ι x) = identityValue x := by
  rw [Desingularization.Functorial.RestrictedCoordinates.cellCoordinates, matrixCoordinates_map,
    Desingularization.Functorial.RestrictedCoordinates.cellMatrix_map_constantCoeff, matrixCoordinates_one]

lemma constantCoeff_translationCoordinates (x : Coordinate r L) : MvPolynomial.constantCoeff (Desingularization.Functorial.RestrictedCoordinates.translationCoordinates (k := k) (r := r) (L := L) x) = identityValue x := by
  cases x with
  | translation l => exact MvPolynomial.constantCoeff_X _ l
  | linear a b => exact MvPolynomial.constantCoeff_C _ _
  | firstTorus => exact MvPolynomial.constantCoeff_C _ _
  | secondTorus => exact MvPolynomial.constantCoeff_C _ _

lemma letterMatrix_inclusion {N : ℕ} (ι : Fin N → CellPosition r) (S : Finset (Fin (r + 2) × Fin (r + 2)))
    (hS : ∀ q : CellPosition r, q.1 ∈ S ↔ ∃ j, ι j = q) : mask S (positionMatrix k r (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι)) = positionMatrix k r (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι) := by
  refine Matrix.ext fun i j => ?_
  simp only [mask, positionMatrix, Matrix.of_apply]
  by_cases h1 : (i, j) ∈ S
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : (i, j) ∈ support (cellLetters r)
    · rw [dif_pos h2]
      exact (incl_of_not_mem_range (fun j' hj' => h1 ((hS ⟨(i, j), h2⟩).2 ⟨j', hj'⟩))).symm
    · rw [dif_neg h2]

lemma subst_groundCoordinateSeries_entry {N : ℕ} (ι : Fin N → CellPosition r) (hι : Function.Injective ι) (S : Finset (Fin (r + 2) × Fin (r + 2)))
    (hSL : S ∈ cellLetters r) (hS : ∀ q : CellPosition r, q.1 ∈ S ↔ ∃ j, ι j = q) (x : Coordinate r L) :
    subst (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ((Sum.inl : CellPosition r → GroupCoordinate r L) ∘ ι)) (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L x) =
      ((Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) ι x : MvPolynomial (Fin N) k) : MvPowerSeries (Fin N) k) := by
  have hw : ∀ s, constantCoeff (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ((Sum.inl : CellPosition r → GroupCoordinate r L) ∘ ι) s) = 0 :=
    fun s => constantCoeff_inclusionVar _ s
  have key : ∀ y : Coordinate r L, (∀ l, y ≠ Coordinate.translation l) →
      subst (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ((Sum.inl : CellPosition r → GroupCoordinate r L) ∘ ι)) (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L y) =
        ((Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) ι y : MvPolynomial (Fin N) k) : MvPowerSeries (Fin N) k) := by
    intro y hy
    rw [Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries_subst_entry hw y hy]
    have hfun : (fun q => Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ((Sum.inl : CellPosition r → GroupCoordinate r L) ∘ ι) (Sum.inl q)) =
        Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ι :=
      funext fun q => incl_comp Sum.inl_injective ι q
    rw [hfun, cellChart_of_mask_eq (cellLetters r) (isClosedDisjointFamily_cellLetters r) hSL _
      (Desingularization.Functorial.RestrictedCoordinates.letterMatrix_inclusion ι S hS),
      Desingularization.Functorial.RestrictedCoordinates.cellCoordinates, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      matrixCoordinates_map, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
      Desingularization.Functorial.RestrictedCoordinates.cellMatrix_map_coe]
  cases x with
  | translation l =>
    have ha : HasSubst (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ((Sum.inl : CellPosition r → GroupCoordinate r L) ∘ ι)) :=
      hasSubst_of_constantCoeff_zero hw
    show subst _ (X (Sum.inr l)) = ((0 : MvPolynomial (Fin N) k) : MvPowerSeries (Fin N) k)
    rw [subst_X ha, MvPolynomial.coe_zero]
    exact incl_of_not_mem_range (fun j hj => Sum.inl_ne_inr hj)
  | linear a b => exact key _ (fun l h => by cases h)
  | firstTorus => exact key _ (fun l h => by cases h)
  | secondTorus => exact key _ (fun l h => by cases h)

lemma entryCoordinates_one {σ : Type} (x : Coordinate r L) :
    matrixCoordinates r L (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries σ k)) x = C (identityValue x) := by
  rw [← Matrix.map_one (MvPowerSeries.C (σ := σ) (R := k)) (map_zero _) (map_one _), ← matrixCoordinates_map,
    matrixCoordinates_one]

private lemma positionMatrix_const_zero {τ : Type} : positionMatrix k r (fun _ => (0 : MvPowerSeries τ k)) = 0 := by
  refine Matrix.ext fun i j => ?_
  simp only [positionMatrix, Matrix.of_apply, Matrix.zero_apply, dite_eq_ite, ite_self]

lemma subst_groundCoordinateSeries_translation (x : Coordinate r L) :
    subst (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L)) (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L x) =
      ((Desingularization.Functorial.RestrictedCoordinates.translationCoordinates (k := k) x : MvPolynomial (Fin L) k) : MvPowerSeries (Fin L) k) := by
  have hw : ∀ s, constantCoeff (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L) s) = 0 :=
    fun s => constantCoeff_inclusionVar _ s
  have key : ∀ y : Coordinate r L, (∀ l, y ≠ Coordinate.translation l) →
      subst (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L)) (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L y) =
        ((Desingularization.Functorial.RestrictedCoordinates.translationCoordinates (k := k) y : MvPolynomial (Fin L) k) : MvPowerSeries (Fin L) k) := by
    intro y hy
    rw [Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries_subst_entry hw y hy]
    have hfun : (fun q => Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L) (Sum.inl q)) =
        fun _ => (0 : MvPowerSeries (Fin L) k) :=
      funext fun q => incl_inr_inl q
    have hT : Desingularization.Functorial.RestrictedCoordinates.translationCoordinates (k := k) (r := r) (L := L) y = MvPolynomial.C (identityValue y) := by
      cases y with
      | translation l => exact absurd rfl (hy l)
      | linear a b => rfl
      | firstTorus => rfl
      | secondTorus => rfl
    rw [hfun, positionMatrix_const_zero, cellChart_zero, hT, MvPolynomial.coe_C]
    exact Desingularization.Functorial.RestrictedCoordinates.entryCoordinates_one y
  cases x with
  | translation l =>
    have ha : HasSubst (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L)) :=
      hasSubst_of_constantCoeff_zero hw
    show subst _ (X (Sum.inr l)) = ((MvPolynomial.X l : MvPolynomial (Fin L) k) : MvPowerSeries (Fin L) k)
    rw [subst_X ha, MvPolynomial.coe_X]
    exact incl_self Sum.inr_injective l
  | linear a b => exact key _ (fun l h => by cases h)
  | firstTorus => exact key _ (fun l h => by cases h)
  | secondTorus => exact key _ (fun l h => by cases h)

end

section

variable (hA : IsRationalAction ρ α)

theorem isRestriction_lower (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) :
    Desingularization.FunctorialResolution.AlgebraicityOfCharts.IsRestrictionOfAction α (_root_.Desingularization.Functorial.BigCellPresentations.lowerPart hA m hm) (Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) (L := L) (_root_.Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm)) := by
  have hcc : ∀ x, subst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ((Sum.inl : CellPosition r → GroupCoordinate r L) ∘ lowerPosition r m hm) i)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) =
      MvPowerSeries.map (algebraMap k K) ((Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) (L := L) (lowerPosition r m hm) x : MvPolynomial (Fin m) k) : MvPowerSeries (Fin m) k) := by
    intro x
    rw [Desingularization.Functorial.TaylorExpansion.coordinateSeries_subst (fun s => constantCoeff_inclusionVar _ s) x,
      Desingularization.Functorial.RestrictedCoordinates.subst_groundCoordinateSeries_entry _ (lowerPosition_injective m hm) _
        (lowerSet_mem_letters (mem_middleIndices hm)) (mem_lowerSet_iff m hm) x]
  exact Desingularization.Functorial.RestrictedCoordinates.isRestriction_of hA (lowerPart hA m hm) ((Sum.inl : CellPosition r → GroupCoordinate r L) ∘ lowerPosition r m hm)
    (lowerPart_apply_expansion hA m hm) _ (Desingularization.Functorial.RestrictedCoordinates.constantCoeff_cellCoordinates _) hcc

theorem isRestriction_upper (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) :
    Desingularization.FunctorialResolution.AlgebraicityOfCharts.IsRestrictionOfAction α (_root_.Desingularization.Functorial.BigCellPresentations.upperPart hA m hm) (Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) (L := L) (_root_.Desingularization.Functorial.BigCellPresentations.upperPosition r m hm)) := by
  have hcc : ∀ x, subst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) ((Sum.inl : CellPosition r → GroupCoordinate r L) ∘ upperPosition r m hm) i)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) =
      MvPowerSeries.map (algebraMap k K) ((Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) (L := L) (upperPosition r m hm) x : MvPolynomial (Fin m) k) : MvPowerSeries (Fin m) k) := by
    intro x
    rw [Desingularization.Functorial.TaylorExpansion.coordinateSeries_subst (fun s => constantCoeff_inclusionVar _ s) x,
      Desingularization.Functorial.RestrictedCoordinates.subst_groundCoordinateSeries_entry _ (upperPosition_injective m hm) _
        (upperSet_mem_letters (mem_middleIndices hm)) (mem_upperSet_iff m hm) x]
  exact Desingularization.Functorial.RestrictedCoordinates.isRestriction_of hA (upperPart hA m hm) ((Sum.inl : CellPosition r → GroupCoordinate r L) ∘ upperPosition r m hm)
    (upperPart_apply_expansion hA m hm) _ (Desingularization.Functorial.RestrictedCoordinates.constantCoeff_cellCoordinates _) hcc

theorem isRestriction_translation : Desingularization.FunctorialResolution.AlgebraicityOfCharts.IsRestrictionOfAction α (_root_.Desingularization.Functorial.BigCellPresentations.translationPart hA) (Desingularization.Functorial.RestrictedCoordinates.translationCoordinates (k := k) (r := r) (L := L)) := by
  have hcc : ∀ x, subst (fun i => map (algebraMap k K) (Desingularization.Functorial.FormalGroupActions.inclusionVar (k := k) (Sum.inr : Fin L → GroupCoordinate r L) i)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) =
      MvPowerSeries.map (algebraMap k K) ((Desingularization.Functorial.RestrictedCoordinates.translationCoordinates (k := k) (r := r) (L := L) x : MvPolynomial (Fin L) k) : MvPowerSeries (Fin L) k) := by
    intro x
    rw [Desingularization.Functorial.TaylorExpansion.coordinateSeries_subst (fun s => constantCoeff_inclusionVar _ s) x,
      Desingularization.Functorial.RestrictedCoordinates.subst_groundCoordinateSeries_translation x]
  exact Desingularization.Functorial.RestrictedCoordinates.isRestriction_of hA (translationPart hA) (Sum.inr : Fin L → GroupCoordinate r L)
    (translationPart_apply_expansion hA) _ Desingularization.Functorial.RestrictedCoordinates.constantCoeff_translationCoordinates hcc

theorem isRestriction_blocks_translation : ∀ q ∈ _root_.Desingularization.Functorial.BigCellPresentations.blockParts hA ++ _root_.Desingularization.Functorial.BigCellPresentations.laterParts hA, ∃ cc : Coordinate r L → MvPolynomial (Fin q.N) k,
    Desingularization.FunctorialResolution.AlgebraicityOfCharts.IsRestrictionOfAction α q cc := by
  intro q hq
  rw [List.mem_append, laterParts, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · obtain ⟨m, hm, rfl | rfl⟩ := mem_blockParts hA hq
    · exact ⟨_, Desingularization.Functorial.RestrictedCoordinates.isRestriction_lower hA m hm⟩
    · exact ⟨_, Desingularization.Functorial.RestrictedCoordinates.isRestriction_upper hA m hm⟩
  · exact ⟨_, Desingularization.Functorial.RestrictedCoordinates.isRestriction_translation hA⟩

theorem fixes_of_isRestriction {q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} {cc : Coordinate r L → MvPolynomial (Fin q.N) k} (hR : Desingularization.FunctorialResolution.AlgebraicityOfCharts.IsRestrictionOfAction α q cc)
    (hu : cc Coordinate.firstTorus = 1) (T : K)
    (hT : α T = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) T * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (MvPolynomial.X Coordinate.firstTorus)) :
    q.τ T = C T := by
  unfold Desingularization.FunctorialResolution.AlgebraicityOfCharts.IsRestrictionOfAction at hR
  have h := hR.2 T (MvPolynomial.C T * MvPolynomial.X Coordinate.firstTorus) 1 (by
    rw [map_one, mul_one, hT, map_mul,
      IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      MvPolynomial.algebraMap_eq])
  simpa [Desingularization.FunctorialResolution.AlgebraicityOfCharts.evalPowerSeries, hu] using h

lemma cellCoordinates_u_lower (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) (L := L) (_root_.Desingularization.Functorial.BigCellPresentations.lowerPosition r m hm) Coordinate.firstTorus = 1 := by
  show (1 + Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k) (lowerPosition r m hm)) (Fin.natAdd r 0) (Fin.natAdd r 0) = 1
  rw [Matrix.add_apply, Matrix.one_apply_eq]
  simp only [Desingularization.Functorial.RestrictedCoordinates.cellMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [Desingularization.Functorial.RestrictedCoordinates.inclusionVariable, dif_neg, add_zero]
    rintro ⟨j, hj⟩
    have h1 := congrArg (fun p : CellPosition r => ((p.1.1 : Fin (r + 2)) : ℕ)) hj
    simp [lowerPosition] at h1
    omega
  · rw [add_zero]

lemma cellCoordinates_u_upper (m : Fin (r + 2)) (hm : 0 < m.val ∧ m.val < r) : Desingularization.Functorial.RestrictedCoordinates.cellCoordinates (k := k) (L := L) (_root_.Desingularization.Functorial.BigCellPresentations.upperPosition r m hm) Coordinate.firstTorus = 1 := by
  show (1 + Desingularization.Functorial.RestrictedCoordinates.cellMatrix (k := k) (upperPosition r m hm)) (Fin.natAdd r 0) (Fin.natAdd r 0) = 1
  rw [Matrix.add_apply, Matrix.one_apply_eq]
  simp only [Desingularization.Functorial.RestrictedCoordinates.cellMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [Desingularization.Functorial.RestrictedCoordinates.inclusionVariable, dif_neg, add_zero]
    rintro ⟨j, hj⟩
    have h1 := congrArg (fun p : CellPosition r => ((p.1.2 : Fin (r + 2)) : ℕ)) hj
    simp [upperPosition] at h1
    omega
  · rw [add_zero]

lemma translationCoordinates_u : Desingularization.Functorial.RestrictedCoordinates.translationCoordinates (k := k) (r := r) (L := L) Coordinate.firstTorus = 1 := by
  show MvPolynomial.C (1 : k) = 1
  exact map_one _

theorem fixes_blocks_translation (T : K)
    (hT : α T = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) T * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (MvPolynomial.X Coordinate.firstTorus)) :
    ∀ q ∈ _root_.Desingularization.Functorial.BigCellPresentations.blockParts hA ++ _root_.Desingularization.Functorial.BigCellPresentations.laterParts hA, q.τ T = C T := by
  intro q hq
  rw [List.mem_append, laterParts, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · obtain ⟨m, hm, rfl | rfl⟩ := mem_blockParts hA hq
    · exact Desingularization.Functorial.RestrictedCoordinates.fixes_of_isRestriction
        (Desingularization.Functorial.RestrictedCoordinates.isRestriction_lower hA m hm)
        (Desingularization.Functorial.RestrictedCoordinates.cellCoordinates_u_lower m hm) T hT
    · exact Desingularization.Functorial.RestrictedCoordinates.fixes_of_isRestriction
        (Desingularization.Functorial.RestrictedCoordinates.isRestriction_upper hA m hm)
        (Desingularization.Functorial.RestrictedCoordinates.cellCoordinates_u_upper m hm) T hT
  · exact Desingularization.Functorial.RestrictedCoordinates.fixes_of_isRestriction
      (Desingularization.Functorial.RestrictedCoordinates.isRestriction_translation hA)
      Desingularization.Functorial.RestrictedCoordinates.translationCoordinates_u T hT

end

end Desingularization.Functorial.RestrictedCoordinates
