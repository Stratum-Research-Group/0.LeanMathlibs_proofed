import Desingularization.FunctorialResolution.BigCellCharts.BigCellFormalGroupLaw
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.Functorial.FractionEvaluation.FractionEvaluation
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open MvPowerSeries

universe u

namespace Desingularization.FunctorialResolution.VectorExtensionFormalGroup

open Desingularization.FunctorialResolution.BigCellCharts Desingularization.FunctorialResolution.VectorExtensionGroup

section

variable (r : ℕ)

def middleIndices : List (Fin (r + 2)) := (List.finRange (r + 2)).filter fun m => decide (0 < m.val ∧ m.val < r)

def reversedCellLetters : List (Finset (Fin (r + 2) × Fin (r + 2))) := diagonalPositions (r + 2) :: ((middleIndices r).map rowBelowDiagonal ++ (middleIndices r).map columnAboveDiagonal)

def cellLetters : List (Finset (Fin (r + 2) × Fin (r + 2))) := (reversedCellLetters r).reverse

lemma countP_reversedCellLetters (i j : Fin (r + 2)) : (reversedCellLetters r).countP (fun S => decide ((i, j) ∈ S)) =
    (blockLetters r).countP (fun S => decide ((i, j) ∈ S)) := by
  have h := countP_standardLetters (fun m : Fin (r + 2) => 0 < m.val ∧ m.val < r) i j
  rw [countP_blockLetters]
  unfold reversedCellLetters middleIndices
  rw [h]
  simp only [Fin.lt_def]
  split_ifs <;> omega

lemma support_reversedCellLetters : support (reversedCellLetters r) = support (blockLetters r) := by
  ext ⟨i, j⟩
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, countP_reversedCellLetters]

theorem isClosedDisjointFamily_reversedCellLetters : IsClosedDisjointFamily (reversedCellLetters r) := by
  have hb := isClosedDisjointFamily_blockLetters r
  refine ⟨fun ⟨i, j⟩ => ?_, ?_⟩
  · rw [countP_reversedCellLetters]
    exact hb.count_le_one (i, j)
  · rw [support_reversedCellLetters]
    exact hb.support_trans

theorem isClosedDisjointFamily_cellLetters : IsClosedDisjointFamily (cellLetters r) := by
  exact IsClosedDisjointFamily.of_perm (List.reverse_perm _) (isClosedDisjointFamily_reversedCellLetters r)

lemma support_cellLetters : support (cellLetters r) = support (blockLetters r) := by
  exact (support_perm (List.reverse_perm _)).trans (support_reversedCellLetters r)

lemma mem_support_cellLetters (i j : Fin (r + 2)) : (i, j) ∈ support (cellLetters r) ↔ i = j ∨ (i.val < r ∧ j.val < r) := by
  rw [support_cellLetters, mem_support_blockLetters]

abbrev CellPosition : Type := Position (cellLetters r)

end

section

variable {r : ℕ} {R : Type*} [CommRing R]

def upperLeftBlock (M : Matrix (Fin (r + 2)) (Fin (r + 2)) R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun a b => M (Fin.castAdd 2 a) (Fin.castAdd 2 b)

lemma apply_eq_zero_of_not_mem_support {M : Matrix (Fin (r + 2)) (Fin (r + 2)) R} (hM : SupportedIn (support (cellLetters r)) (M - 1))
    {i j : Fin (r + 2)} (h : (i, j) ∉ support (cellLetters r)) : M i j = 0 := by
  have hij : i ≠ j := fun e => h ((mem_support_cellLetters r i j).2 (Or.inl e))
  have h0 := supportedIn_iff.1 hM i j h
  rwa [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] at h0

lemma upperLeftBlock_mul {M M' : Matrix (Fin (r + 2)) (Fin (r + 2)) R} (hM : SupportedIn (support (cellLetters r)) (M - 1))
    (hM' : SupportedIn (support (cellLetters r)) (M' - 1)) : upperLeftBlock (M * M') = upperLeftBlock M * upperLeftBlock M' := by
  ext a b
  simp only [upperLeftBlock, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_add]
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [apply_eq_zero_of_not_mem_support hM, zero_mul]
  simp only [mem_support_cellLetters, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, not_or, not_and]
  have := a.isLt
  omega

lemma mul_apply_torus_diagonal {M M' : Matrix (Fin (r + 2)) (Fin (r + 2)) R} (hM : SupportedIn (support (cellLetters r)) (M - 1))
    (hM' : SupportedIn (support (cellLetters r)) (M' - 1)) (c : Fin 2) :
    (M * M') (Fin.natAdd r c) (Fin.natAdd r c) = M (Fin.natAdd r c) (Fin.natAdd r c) * M' (Fin.natAdd r c) (Fin.natAdd r c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.natAdd r c)]
  · intro t _ ht
    rw [apply_eq_zero_of_not_mem_support hM, zero_mul]
    simp only [mem_support_cellLetters, Fin.ext_iff, Fin.val_natAdd, not_or, not_and]
    have : t.val ≠ r + c.val := fun e => ht (Fin.ext e)
    omega
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (r)

def matrixCoordinates (L : ℕ) (M : Matrix (Fin (r + 2)) (Fin (r + 2)) R) : Coordinate r L → R
  | .linear a b => M (Fin.castAdd 2 a) (Fin.castAdd 2 b)
  | .firstTorus => M (Fin.natAdd r 0) (Fin.natAdd r 0)
  | .secondTorus => M (Fin.natAdd r 1) (Fin.natAdd r 1)
  | .translation _ => 0

variable {r}

theorem aeval_matrixCoordinates_mul {k : Type*} [CommRing k] [Algebra k R] (L : ℕ) {M M' : Matrix (Fin (r + 2)) (Fin (r + 2)) R}
    (hM : SupportedIn (support (cellLetters r)) (M - 1)) (hM' : SupportedIn (support (cellLetters r)) (M' - 1)) (P : MvPolynomial (Coordinate r L) k) :
    MvPolynomial.aeval (matrixCoordinates r L (M * M')) P =
      MvPolynomial.aeval (Sum.elim (matrixCoordinates r L M) (matrixCoordinates r L M')) (comultiplication r L k P) := by
  change (MvPolynomial.aeval (matrixCoordinates r L (M * M'))) P =
    ((MvPolynomial.aeval (Sum.elim (matrixCoordinates r L M) (matrixCoordinates r L M'))).comp (comultiplication r L k)) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro x
  rw [MvPolynomial.aeval_X, AlgHom.comp_apply, comultiplication, MvPolynomial.aeval_X]
  cases x with
  | linear a b =>
    have h := congrFun (congrFun (upperLeftBlock_mul hM hM') a) b
    simp only [upperLeftBlock, Matrix.of_apply, Matrix.mul_apply] at h
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, matrixCoordinates]
    rw [← h, Matrix.mul_apply]
  | firstTorus =>
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, matrixCoordinates]
    exact mul_apply_torus_diagonal hM hM' 0
  | secondTorus =>
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, matrixCoordinates]
    exact mul_apply_torus_diagonal hM hM' 1
  | translation l =>
    simp only [MvPolynomial.aeval_X, Sum.elim_inl, matrixCoordinates]

theorem aeval_matrixCoordinates_determinant {k : Type*} [CommRing k] [Algebra k R] (L : ℕ) (M : Matrix (Fin (r + 2)) (Fin (r + 2)) R) :
    MvPolynomial.aeval (matrixCoordinates r L M) (determinant r L k) =
      (upperLeftBlock M).det * M (Fin.natAdd r 0) (Fin.natAdd r 0) * M (Fin.natAdd r 1) (Fin.natAdd r 1) := by
  have hdet : (MvPolynomial.aeval (matrixCoordinates r L M)).mapMatrix
      (Matrix.of fun a b => (MvPolynomial.X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) k)) = upperLeftBlock M := by
    ext a b
    simp [AlgHom.mapMatrix_apply, matrixCoordinates, upperLeftBlock]
  rw [determinant, map_mul, map_mul, AlgHom.map_det, hdet, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

theorem aeval_matrixCoordinates_mul_determinant {k : Type*} [CommRing k] [Algebra k R] (L : ℕ) {M M' : Matrix (Fin (r + 2)) (Fin (r + 2)) R}
    (hM : SupportedIn (support (cellLetters r)) (M - 1)) (hM' : SupportedIn (support (cellLetters r)) (M' - 1)) :
    MvPolynomial.aeval (matrixCoordinates r L (M * M')) (determinant r L k) =
      MvPolynomial.aeval (matrixCoordinates r L M) (determinant r L k) * MvPolynomial.aeval (matrixCoordinates r L M') (determinant r L k) := by
  rw [aeval_matrixCoordinates_determinant, aeval_matrixCoordinates_determinant, aeval_matrixCoordinates_determinant,
    upperLeftBlock_mul hM hM', Matrix.det_mul, mul_apply_torus_diagonal hM hM' 0, mul_apply_torus_diagonal hM hM' 1]
  ring

end

section

open Desingularization.Functorial.FractionEvaluation

variable (k : Type u) [Field k] (r L : ℕ)

lemma hasSubst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ k} (h : ∀ i, constantCoeff (a i) = 0) : HasSubst a := by
  exact MvPowerSeries.hasSubst_of_constantCoeff_zero h

noncomputable def cellMatrix {τ : Type} (e : CellPosition r → τ) : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries τ k) :=
  cellChart (cellLetters r) (genericMatrix k (support (cellLetters r)) e)

noncomputable def positionMatrix {τ : Type} (w : CellPosition r → MvPowerSeries τ k) : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries τ k) :=
  Matrix.of fun i j => if h : (i, j) ∈ support (cellLetters r) then w ⟨(i, j), h⟩ else 0

noncomputable def cellCoordinates : Coordinate r L → MvPowerSeries (CellPosition r) k := matrixCoordinates r L (cellMatrix k r id)

noncomputable def evalAtCell : MvPolynomial (Coordinate r L) k →ₐ[k] MvPowerSeries (CellPosition r) k := MvPolynomial.aeval (cellCoordinates k r L)

noncomputable def determinantSeries : MvPowerSeries (CellPosition r) k := evalAtCell k r L (determinant r L k)

noncomputable def representationSeries (ρ : LinearRepresentationData k r L) (l m : Fin L) : MvPowerSeries (CellPosition r) k :=
  evalAtCell k r L (ρ.matrix l m) * Ring.inverse (determinantSeries k r L) ^ ρ.determinantExponent

variable {k r L}

lemma entriesOrderAtLeast_positionMatrix {τ : Type} {w : CellPosition r → MvPowerSeries τ k} (hw : ∀ p, constantCoeff (w p) = 0) :
    EntriesOrderAtLeast 1 (positionMatrix k r w) := by
  intro i j
  simp only [positionMatrix, Matrix.of_apply]
  split_ifs with h
  · exact orderAtLeast_one_iff.2 (hw _)
  · exact orderAtLeast_zero 1

lemma matrixCoordinates_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin (r + 2)) (Fin (r + 2)) R)
    (x : Coordinate r L) : φ (matrixCoordinates r L M x) = matrixCoordinates r L (M.map φ) x := by
  cases x <;> simp [matrixCoordinates, Matrix.map_apply]

lemma map_subst_cellMatrix {τ : Type} {w : CellPosition r → MvPowerSeries τ k} (hw : ∀ p, constantCoeff (w p) = 0) :
    (cellMatrix k r id).map (subst w) = cellChart (cellLetters r) (positionMatrix k r w) := by
  have ha := hasSubst_of_constantCoeff_eq_zero k hw
  have h1 := cellChart_map (substAlgHom ha).toRingHom (cellLetters r) (genericMatrix k (support (cellLetters r)) (id : CellPosition r → CellPosition r))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom] at h1
  rw [cellMatrix, h1, genericMatrix_subst _ _ hw]
  rfl

theorem subst_evalAtCell {τ : Type} {w : CellPosition r → MvPowerSeries τ k} (hw : ∀ p, constantCoeff (w p) = 0)
    (P : MvPolynomial (Coordinate r L) k) :
    subst w (evalAtCell k r L P) = MvPolynomial.aeval (matrixCoordinates r L (cellChart (cellLetters r) (positionMatrix k r w))) P := by
  have ha := hasSubst_of_constantCoeff_eq_zero k hw
  rw [evalAtCell, ← coe_substAlgHom ha, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext x
  rw [cellCoordinates, ← map_subst_cellMatrix hw]
  have h1 := matrixCoordinates_map (L := L) (substAlgHom ha).toRingHom (cellMatrix k r id) x
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom] at h1
  rw [coe_substAlgHom, h1]

lemma positionMatrix_X {τ : Type} (e : CellPosition r → τ) : positionMatrix k r (fun p => (X (e p) : MvPowerSeries τ k)) = genericMatrix k (support (cellLetters r)) e := rfl

lemma positionMatrix_formalLaw {τ : Type} {w1 w2 : CellPosition r → MvPowerSeries τ k} (h1 : ∀ p, constantCoeff (w1 p) = 0)
    (h2 : ∀ p, constantCoeff (w2 p) = 0) :
    positionMatrix k r (fun p => subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) p)) = chartProduct (cellLetters r) (positionMatrix k r w2) (positionMatrix k r w1) := by
  have hL := isClosedDisjointFamily_cellLetters r
  have ha : ∀ s, constantCoeff (Sum.elim w1 w2 s) = 0 := by
    rintro (s | s)
    · exact h1 s
    · exact h2 s
  have key := map_subst_chartProduct (k := k) (cellLetters r) hL (Sum.elim w1 w2) ha
    (entriesOrderAtLeast_one_genericMatrix (support (cellLetters r)) Sum.inr)
    (entriesOrderAtLeast_one_genericMatrix (support (cellLetters r)) Sum.inl)
  rw [genericMatrix_subst _ _ ha, genericMatrix_subst _ _ ha] at key
  have e1 : (Matrix.of fun i j => if h : (i, j) ∈ support (cellLetters r) then Sum.elim w1 w2 (Sum.inl ⟨(i, j), h⟩) else 0) =
      positionMatrix k r w1 := rfl
  have e2 : (Matrix.of fun i j => if h : (i, j) ∈ support (cellLetters r) then Sum.elim w1 w2 (Sum.inr ⟨(i, j), h⟩) else 0) =
      positionMatrix k r w2 := rfl
  rw [e1, e2] at key
  refine Matrix.ext fun i j => ?_
  simp only [positionMatrix, Matrix.of_apply]
  split_ifs with h
  · have := congrFun (congrFun key i) j
    rw [Matrix.map_apply] at this
    rw [formalLaw]
    exact this
  · symm
    exact supportedIn_iff.1 (chartProduct_spec _ hL (entriesOrderAtLeast_positionMatrix h2) (entriesOrderAtLeast_positionMatrix h1)).1.2 i j h

lemma cellChart_positionMatrix_formalLaw {τ : Type} {w1 w2 : CellPosition r → MvPowerSeries τ k} (h1 : ∀ p, constantCoeff (w1 p) = 0)
    (h2 : ∀ p, constantCoeff (w2 p) = 0) :
    cellChart (cellLetters r) (positionMatrix k r fun p => subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) p)) =
      cellChart (cellLetters r) (positionMatrix k r w2) * cellChart (cellLetters r) (positionMatrix k r w1) := by
  rw [positionMatrix_formalLaw h1 h2]
  exact (chartProduct_spec _ (isClosedDisjointFamily_cellLetters r) (entriesOrderAtLeast_positionMatrix h2) (entriesOrderAtLeast_positionMatrix h1)).2

lemma isUnit_of_constantCoeff_ne_zero {σ : Type} {F : MvPowerSeries σ k} (h : constantCoeff F ≠ 0) : IsUnit F := by
  exact MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)

lemma constantCoeff_subst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {w : σ → MvPowerSeries τ k} (hw : ∀ p, constantCoeff (w p) = 0)
    (F : MvPowerSeries σ k) : constantCoeff (subst w F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_eq_zero k hw
  have hC : constantCoeff (algebraMap k (MvPowerSeries σ k) (constantCoeff F)) = constantCoeff F := by
    rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C]
  have hCτ : constantCoeff (algebraMap k (MvPowerSeries τ k) (constantCoeff F)) = constantCoeff F := by
    rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C]
  have hsplit : F = algebraMap k (MvPowerSeries σ k) (constantCoeff F) + (F - algebraMap k (MvPowerSeries σ k) (constantCoeff F)) := by ring
  have h0 : constantCoeff (F - algebraMap k (MvPowerSeries σ k) (constantCoeff F)) = 0 := by rw [map_sub, hC, sub_self]
  conv_lhs => rw [hsplit]
  rw [← coe_substAlgHom ha, map_add, AlgHom.commutes, map_add, coe_substAlgHom ha, MvPowerSeries.constantCoeff_subst_eq_zero ha hw h0, add_zero, hCτ]

lemma constantCoeff_evalAtCell (P : MvPolynomial (Coordinate r L) k) : constantCoeff (evalAtCell k r L P) = MvPolynomial.aeval (matrixCoordinates r L (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) k)) P := by
  have hgen : (genericMatrix k (support (cellLetters r)) (id : CellPosition r → CellPosition r)).map (constantCoeff : MvPowerSeries (CellPosition r) k →+* k) = 0 := by
    ext i j
    simp only [genericMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> simp
  have hone : (cellMatrix k r id).map (constantCoeff : MvPowerSeries (CellPosition r) k →+* k) = 1 := by
    rw [cellMatrix, cellChart_map, hgen, cellChart_zero]
  have hext : (constantCoeff : MvPowerSeries (CellPosition r) k →+* k).comp (evalAtCell k r L).toRingHom =
      (MvPolynomial.aeval (matrixCoordinates r L (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) k))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAtCell, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C]
    · intro x
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalAtCell,
        MvPolynomial.aeval_X, cellCoordinates]
      rw [matrixCoordinates_map, hone]
  exact RingHom.congr_fun hext P

lemma matrixCoordinates_one : matrixCoordinates r L (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) k) = identityValue := by
  funext x
  cases x <;> simp [matrixCoordinates, identityValue, Matrix.one_apply]

lemma aeval_matrixCoordinates_one (P : MvPolynomial (Coordinate r L) k) :
    MvPolynomial.aeval (matrixCoordinates r L (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) k)) P = MvPolynomial.eval identityValue P := by
  rw [matrixCoordinates_one]
  rfl

lemma constantCoeff_determinantSeries : constantCoeff (determinantSeries k r L) = 1 := by
  have h1 : upperLeftBlock (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) k) = 1 := by
    ext a b
    simp [upperLeftBlock, Matrix.one_apply]
  rw [determinantSeries, constantCoeff_evalAtCell, aeval_matrixCoordinates_determinant, h1]
  simp

lemma isUnit_determinantSeries : IsUnit (determinantSeries k r L) := by
  apply isUnit_of_constantCoeff_ne_zero
  rw [constantCoeff_determinantSeries]
  exact one_ne_zero

end

section

open Desingularization.Functorial.FractionEvaluation

variable {k : Type u} [Field k] {r L : ℕ}

lemma inverse_mul_of_isUnit {R : Type*} [CommRing R] {a b : R} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  rw [Ring.mul_inverse_rev, mul_comm]

lemma subst_representationSeries (ρ : LinearRepresentationData k r L) {τ : Type} {w : CellPosition r → MvPowerSeries τ k} (hw : ∀ p, constantCoeff (w p) = 0)
    (l m : Fin L) :
    subst w (representationSeries k r L ρ l m) = subst w (evalAtCell k r L (ρ.matrix l m)) * Ring.inverse (subst w (determinantSeries k r L)) ^ ρ.determinantExponent := by
  have ha := hasSubst_of_constantCoeff_eq_zero k hw
  have hinv := map_ring_inverse (substAlgHom ha).toRingHom (isUnit_determinantSeries (k := k) (r := r) (L := L))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hinv
  rw [representationSeries, ← coe_substAlgHom ha, map_mul, map_pow, hinv]

lemma isUnit_subst_determinantSeries {τ : Type} {w : CellPosition r → MvPowerSeries τ k} (hw : ∀ p, constantCoeff (w p) = 0) :
    IsUnit (subst w (determinantSeries k r L)) := by
  have ha := hasSubst_of_constantCoeff_eq_zero k hw
  rw [← coe_substAlgHom ha]
  exact isUnit_determinantSeries.map (substAlgHom ha)

private lemma matrixCoordinates_one_of_commRing {R : Type*} [CommRing R] :
    matrixCoordinates r L (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) R) = identityValue := by
  funext x
  cases x <;> simp [matrixCoordinates, identityValue, Matrix.one_apply]

theorem representationSeries_at_zero (ρ : LinearRepresentationData k r L) {τ : Type} (l m : Fin L) :
    subst (fun _ => (0 : MvPowerSeries τ k)) (representationSeries k r L ρ l m) = if l = m then 1 else 0 := by
  have h0 : ∀ p : CellPosition r, constantCoeff ((fun _ => (0 : MvPowerSeries τ k)) p) = 0 := fun _ => map_zero _
  have hpm : positionMatrix k r (fun _ => (0 : MvPowerSeries τ k)) = 0 := by
    refine Matrix.ext fun i j => ?_
    simp [positionMatrix]
  have hid : (identityValue : Coordinate r L → MvPowerSeries τ k) = algebraMap k (MvPowerSeries τ k) ∘ identityValue := by
    funext x
    cases x <;> simp [identityValue] <;> split_ifs <;> simp
  have hev : ∀ P, subst (fun _ => (0 : MvPowerSeries τ k)) (evalAtCell k r L P) =
      algebraMap k (MvPowerSeries τ k) (MvPolynomial.eval identityValue P) := by
    intro P
    rw [subst_evalAtCell h0, hpm, cellChart_zero, matrixCoordinates_one_of_commRing, hid, MvPolynomial.aeval_algebraMap_apply]
    rfl
  have hd : MvPolynomial.eval identityValue (determinant r L k) = 1 := by
    rw [← aeval_matrixCoordinates_one, ← constantCoeff_evalAtCell]
    exact constantCoeff_determinantSeries
  rw [subst_representationSeries ρ h0, hev, determinantSeries, hev, hd, ρ.eval_identity, map_one, Ring.inverse_one, one_pow, mul_one]
  split_ifs <;> simp

theorem representationSeries_mul (ρ : LinearRepresentationData k r L) {τ : Type} {w1 w2 : CellPosition r → MvPowerSeries τ k}
    (h1 : ∀ p, constantCoeff (w1 p) = 0) (h2 : ∀ p, constantCoeff (w2 p) = 0) (l q : Fin L) :
    subst (fun p => subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) p)) (representationSeries k r L ρ l q) =
      ∑ m, subst w2 (representationSeries k r L ρ l m) * subst w1 (representationSeries k r L ρ m q) := by
  have hL := isClosedDisjointFamily_cellLetters r
  have ha : ∀ s, constantCoeff (Sum.elim w1 w2 s) = 0 := by
    rintro (s | s)
    · exact h1 s
    · exact h2 s
  have hW : ∀ p, constantCoeff (subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) p)) = 0 := fun p => by
    rw [constantCoeff_subst_of_constantCoeff_eq_zero ha, constantCoeff_formalLaw _ hL]
  have hprod := cellChart_positionMatrix_formalLaw h1 h2
  have hs1 := cellChart_sub_one_supportedIn (R := MvPowerSeries τ k) hL (positionMatrix k r w1)
  have hs2 := cellChart_sub_one_supportedIn (R := MvPowerSeries τ k) hL (positionMatrix k r w2)
  have key : ∀ P, subst (fun p => subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) p)) (evalAtCell k r L P) =
      MvPolynomial.aeval (Sum.elim (matrixCoordinates r L (cellChart (cellLetters r) (positionMatrix k r w2)))
        (matrixCoordinates r L (cellChart (cellLetters r) (positionMatrix k r w1)))) (comultiplication r L k P) := by
    intro P
    rw [subst_evalAtCell hW, hprod, aeval_matrixCoordinates_mul L hs2 hs1]
  have hdet : subst (fun p => subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) p)) (determinantSeries k r L) =
      subst w2 (determinantSeries k r L) * subst w1 (determinantSeries k r L) := by
    rw [determinantSeries, subst_evalAtCell hW, hprod, aeval_matrixCoordinates_mul_determinant L hs2 hs1,
      subst_evalAtCell h2, subst_evalAtCell h1]
  rw [subst_representationSeries ρ hW, key, ρ.comultiplication_eq, hdet,
    inverse_mul_of_isUnit (isUnit_subst_determinantSeries h2) (isUnit_subst_determinantSeries h1), mul_pow, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [subst_representationSeries ρ h2, subst_representationSeries ρ h1, subst_evalAtCell h2, subst_evalAtCell h1, map_mul,
    MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring

variable (k r L)

abbrev GroupCoordinate : Type := CellPosition r ⊕ Fin L

variable {k r L}

noncomputable def groupLaw (ρ : LinearRepresentationData k r L) : GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k
  | .inl p => subst (Sum.elim (fun q => X (Sum.inl (Sum.inl q))) (fun q => X (Sum.inr (Sum.inl q))) :
      CellPosition r ⊕ CellPosition r → MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k) (formalLaw (k := k) (cellLetters r) p)
  | .inr l => X (Sum.inr (Sum.inr l)) + ∑ m, subst (fun q => (X (Sum.inr (Sum.inl q)) :
      MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k)) (representationSeries k r L ρ l m) * X (Sum.inl (Sum.inr m))

theorem subst_groupLaw_cell (ρ : LinearRepresentationData k r L) {τ : Type} {b : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries τ k}
    (hb : ∀ v, constantCoeff (b v) = 0) (p : CellPosition r) :
    subst b (groupLaw ρ (.inl p)) =
      subst (Sum.elim (fun q => b (.inl (.inl q))) (fun q => b (.inr (.inl q)))) (formalLaw (k := k) (cellLetters r) p) := by
  have hb' := hasSubst_of_constantCoeff_eq_zero k hb
  have hX : HasSubst (Sum.elim (fun q => X (Sum.inl (Sum.inl q))) (fun q => X (Sum.inr (Sum.inl q))) :
      CellPosition r ⊕ CellPosition r → MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k) :=
    hasSubst_of_constantCoeff_eq_zero k (by rintro (q | q) <;> exact constantCoeff_X _)
  rw [groupLaw, subst_comp_subst_apply hX hb']
  congr 1
  funext s
  rcases s with q | q <;> simp [subst_X hb']

theorem subst_groupLaw_translation (ρ : LinearRepresentationData k r L) {τ : Type} {b : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries τ k}
    (hb : ∀ v, constantCoeff (b v) = 0) (l : Fin L) :
    subst b (groupLaw ρ (.inr l)) =
      b (.inr (.inr l)) + ∑ m, subst (fun q => b (.inr (.inl q))) (representationSeries k r L ρ l m) * b (.inl (.inr m)) := by
  have hb' := hasSubst_of_constantCoeff_eq_zero k hb
  have hX : HasSubst (fun q => (X (Sum.inr (Sum.inl q)) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k)) :=
    hasSubst_of_constantCoeff_eq_zero k (fun q => constantCoeff_X _)
  rw [groupLaw, ← coe_substAlgHom hb', map_add, map_sum]
  simp only [map_mul, coe_substAlgHom hb', subst_X hb', subst_comp_subst_apply hX hb']

theorem constantCoeff_groupLaw (ρ : LinearRepresentationData k r L) (i : GroupCoordinate r L) : constantCoeff (groupLaw ρ i) = 0 := by
  rcases i with p | l
  · rw [groupLaw, constantCoeff_subst_of_constantCoeff_eq_zero (by rintro (q | q) <;> exact constantCoeff_X _),
      constantCoeff_formalLaw _ (isClosedDisjointFamily_cellLetters r)]
  · simp [groupLaw]

end

section

variable {k : Type u} [Field k] {r L : ℕ}

theorem groupLaw_unit_right (ρ : LinearRepresentationData k r L) (i : GroupCoordinate r L) :
    subst (Sum.elim (fun j => X j) (fun _ => 0) : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L) k) (groupLaw ρ i) = X i := by
  have hb : ∀ v, constantCoeff ((Sum.elim (fun j => X j) (fun _ => 0) :
      GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L) k) v) = 0 := by
    rintro (v | v) <;> simp
  rcases i with p | l
  · rw [subst_groupLaw_cell ρ hb]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hY : HasSubst (fun q : CellPosition r => (X (Sum.inl q) : MvPowerSeries (GroupCoordinate r L) k)) :=
      hasSubst_of_constantCoeff_eq_zero k (fun q => constantCoeff_X _)
    have hZ : HasSubst (Sum.elim (fun j => X j) (fun _ => 0) : CellPosition r ⊕ CellPosition r → MvPowerSeries (CellPosition r) k) :=
      hasSubst_of_constantCoeff_eq_zero k (by rintro (q | q) <;> simp)
    have h2 := congrArg (subst (fun q : CellPosition r => (X (Sum.inl q) : MvPowerSeries (GroupCoordinate r L) k)))
      (formalLaw_unit_right (k := k) (cellLetters r) (isClosedDisjointFamily_cellLetters r) p)
    rw [subst_comp_subst_apply hZ hY, subst_X hY] at h2
    rw [← h2]
    congr 1
    funext s
    rcases s with q | q
    · simp [subst_X hY]
    · simp [subst_zero_of_hasSubst hY]
  · rw [subst_groupLaw_translation ρ hb]
    simp only [Sum.elim_inl, Sum.elim_inr, representationSeries_at_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, zero_add]

theorem groupLaw_unit_left (ρ : LinearRepresentationData k r L) (i : GroupCoordinate r L) :
    subst (Sum.elim (fun _ => 0) (fun j => X j) : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L) k) (groupLaw ρ i) = X i := by
  have hb : ∀ v, constantCoeff ((Sum.elim (fun _ => 0) (fun j => X j) :
      GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L) k) v) = 0 := by
    rintro (v | v) <;> simp
  rcases i with p | l
  · rw [subst_groupLaw_cell ρ hb]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hY : HasSubst (fun q : CellPosition r => (X (Sum.inl q) : MvPowerSeries (GroupCoordinate r L) k)) :=
      hasSubst_of_constantCoeff_eq_zero k (fun q => constantCoeff_X _)
    have hZ : HasSubst (Sum.elim (fun _ => 0) (fun j => X j) : CellPosition r ⊕ CellPosition r → MvPowerSeries (CellPosition r) k) :=
      hasSubst_of_constantCoeff_eq_zero k (by rintro (q | q) <;> simp)
    have h2 := congrArg (subst (fun q : CellPosition r => (X (Sum.inl q) : MvPowerSeries (GroupCoordinate r L) k)))
      (formalLaw_unit_left (k := k) (cellLetters r) (isClosedDisjointFamily_cellLetters r) p)
    rw [subst_comp_subst_apply hZ hY, subst_X hY] at h2
    rw [← h2]
    congr 1
    funext s
    rcases s with q | q
    · simp [subst_zero_of_hasSubst hY]
    · simp [subst_X hY]
  · rw [subst_groupLaw_translation ρ hb]
    simp

private lemma positionMatrix_injective {τ : Type} {w w' : CellPosition r → MvPowerSeries τ k}
    (h : positionMatrix k r w = positionMatrix k r w') : w = w' := by
  funext p
  rcases p with ⟨⟨i, j⟩, hp⟩
  have h' := congrFun (congrFun h i) j
  simpa [positionMatrix, hp] using h'

private lemma formalLaw_subst_assoc {τ : Type} {w1 w2 w3 : CellPosition r → MvPowerSeries τ k}
    (h1 : ∀ p, constantCoeff (w1 p) = 0) (h2 : ∀ p, constantCoeff (w2 p) = 0) (h3 : ∀ p, constantCoeff (w3 p) = 0)
    (p : CellPosition r) :
    subst (Sum.elim (fun q => subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) q)) w3) (formalLaw (k := k) (cellLetters r) p) =
      subst (Sum.elim w1 (fun q => subst (Sum.elim w2 w3) (formalLaw (k := k) (cellLetters r) q))) (formalLaw (k := k) (cellLetters r) p) := by
  have hL := isClosedDisjointFamily_cellLetters r
  have hc : ∀ {v1 v2 : CellPosition r → MvPowerSeries τ k}, (∀ p, constantCoeff (v1 p) = 0) →
      (∀ p, constantCoeff (v2 p) = 0) → ∀ q, constantCoeff (subst (Sum.elim v1 v2) (formalLaw (k := k) (cellLetters r) q)) = 0 := by
    intro v1 v2 e1 e2 q
    have e : ∀ s, constantCoeff (Sum.elim v1 v2 s) = 0 := by
      rintro (s | s)
      · exact e1 s
      · exact e2 s
    rw [constantCoeff_subst_of_constantCoeff_eq_zero e, constantCoeff_formalLaw _ hL]
  have H : (fun q => subst (Sum.elim (fun q => subst (Sum.elim w1 w2) (formalLaw (k := k) (cellLetters r) q)) w3)
        (formalLaw (k := k) (cellLetters r) q)) =
      (fun q => subst (Sum.elim w1 (fun q => subst (Sum.elim w2 w3) (formalLaw (k := k) (cellLetters r) q)))
        (formalLaw (k := k) (cellLetters r) q)) := by
    apply positionMatrix_injective
    rw [positionMatrix_formalLaw (hc h1 h2) h3, positionMatrix_formalLaw h1 (hc h2 h3), positionMatrix_formalLaw h1 h2,
      positionMatrix_formalLaw h2 h3]
    exact (chartProduct_assoc _ hL (entriesOrderAtLeast_positionMatrix h3) (entriesOrderAtLeast_positionMatrix h2)
      (entriesOrderAtLeast_positionMatrix h1)).symm
  exact congrFun H p

theorem groupLaw_assoc (ρ : LinearRepresentationData k r L) (i : GroupCoordinate r L) :
    subst (Sum.elim
        (fun j => subst (Sum.elim (fun l => X (Sum.inl l)) (fun l => X (Sum.inr (Sum.inl l))) :
          GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) (groupLaw ρ j))
        (fun j => X (Sum.inr (Sum.inr j)))) (groupLaw ρ i) =
    subst (Sum.elim (fun j => X (Sum.inl j))
        (fun j => subst (Sum.elim (fun l => X (Sum.inr (Sum.inl l))) (fun l => X (Sum.inr (Sum.inr l))) :
          GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) (groupLaw ρ j))) (groupLaw ρ i) := by
  have hXY : ∀ v, constantCoeff ((Sum.elim (fun l => X (Sum.inl l)) (fun l => X (Sum.inr (Sum.inl l))) : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) v) = 0 := by
    rintro (v | v) <;> exact constantCoeff_X _
  have hYZ : ∀ v, constantCoeff ((Sum.elim (fun l => X (Sum.inr (Sum.inl l))) (fun l => X (Sum.inr (Sum.inr l))) : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) v) = 0 := by
    rintro (v | v) <;> exact constantCoeff_X _
  have hbL : ∀ v, constantCoeff ((Sum.elim (fun j => subst (Sum.elim (fun l => X (Sum.inl l)) (fun l => X (Sum.inr (Sum.inl l))) : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) (groupLaw ρ j)) (fun j => X (Sum.inr (Sum.inr j))) :
      GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) v) = 0 := by
    rintro (v | v)
    · simp only [Sum.elim_inl]
      rw [constantCoeff_subst_of_constantCoeff_eq_zero hXY, constantCoeff_groupLaw]
    · exact constantCoeff_X _
  have hbR : ∀ v, constantCoeff ((Sum.elim (fun j => X (Sum.inl j)) (fun j => subst (Sum.elim (fun l => X (Sum.inr (Sum.inl l))) (fun l => X (Sum.inr (Sum.inr l))) : GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) (groupLaw ρ j)) :
      GroupCoordinate r L ⊕ GroupCoordinate r L → MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) v) = 0 := by
    rintro (v | v)
    · exact constantCoeff_X _
    · simp only [Sum.elim_inr]
      rw [constantCoeff_subst_of_constantCoeff_eq_zero hYZ, constantCoeff_groupLaw]
  have hx : ∀ q : CellPosition r, constantCoeff
      (X (Sum.inl (Sum.inl q)) : MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) = 0 :=
    fun q => constantCoeff_X _
  have hy : ∀ q : CellPosition r, constantCoeff
      (X (Sum.inr (Sum.inl (Sum.inl q))) : MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) = 0 :=
    fun q => constantCoeff_X _
  have hz : ∀ q : CellPosition r, constantCoeff
      (X (Sum.inr (Sum.inr (Sum.inl q))) : MvPowerSeries (GroupCoordinate r L ⊕ (GroupCoordinate r L ⊕ GroupCoordinate r L)) k) = 0 :=
    fun q => constantCoeff_X _
  rcases i with p | l
  · rw [subst_groupLaw_cell ρ hbL, subst_groupLaw_cell ρ hbR]
    simp only [Sum.elim_inl, Sum.elim_inr, subst_groupLaw_cell ρ hXY, subst_groupLaw_cell ρ hYZ]
    exact formalLaw_subst_assoc hx hy hz p
  · rw [subst_groupLaw_translation ρ hbL, subst_groupLaw_translation ρ hbR]
    simp only [Sum.elim_inl, Sum.elim_inr, subst_groupLaw_translation ρ hXY, subst_groupLaw_translation ρ hYZ,
      subst_groupLaw_cell ρ hYZ, representationSeries_mul ρ hy hz]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, add_assoc]
    congr 2
    exact Finset.sum_comm

variable (k r L)

noncomputable def formalGroupLaw (ρ : LinearRepresentationData k r L) : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k (GroupCoordinate r L) where
  mul := groupLaw ρ
  constantCoeff_mul := constantCoeff_groupLaw ρ
  unit_right := groupLaw_unit_right ρ
  unit_left := groupLaw_unit_left ρ
  assoc := groupLaw_assoc ρ

noncomputable def cellFormalGroupLaw : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k (CellPosition r) := bigCellFormalGroupLaw (cellLetters r) (isClosedDisjointFamily_cellLetters r)

end

end Desingularization.FunctorialResolution.VectorExtensionFormalGroup
