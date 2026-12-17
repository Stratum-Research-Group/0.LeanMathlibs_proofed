import Desingularization.FunctorialResolution.VectorExtensionFormalGroup.VectorExtensionFormalGroup
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open MvPowerSeries

universe u

namespace Desingularization.Functorial.TaylorExpansion

open Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.VectorExtensionFormalGroup Desingularization.Functorial.FractionEvaluation Desingularization.Functorial.FormalGroupActions Desingularization.FunctorialResolution.BigCellCharts Desingularization.SemistableReduction.BallFamilies.FlattenSeries

variable (k K : Type u) [Field k] [Field K] [Algebra k K] (r L : ℕ)

noncomputable def groundCoordinateSeries : Coordinate r L → MvPowerSeries (GroupCoordinate r L) k
  | .translation l => X (Sum.inr l)
  | x => subst (fun q => X (Sum.inl q)) (cellCoordinates k r L x)

noncomputable def coordinateSeries (x : Coordinate r L) : MvPowerSeries (GroupCoordinate r L) K := map (algebraMap k K) (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L x)

noncomputable def localExpansion : MvPolynomial (Coordinate r L) K →+* MvPowerSeries (GroupCoordinate r L) K :=
  MvPolynomial.eval₂Hom C (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L)

noncomputable def pairExpansion : MvPolynomial (Coordinate r L ⊕ Coordinate r L) K →+* MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K :=
  MvPolynomial.eval₂Hom C (Sum.elim (fun x => subst (fun m => X (Sum.inr m)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x))
    (fun x => subst (fun m => X (Sum.inl m)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x)))

variable {k K r L}

private lemma constantCoeff_cellCoordinates_eq (x : Coordinate r L) :
    constantCoeff (cellCoordinates k r L x) = identityValue x := by
  have h := constantCoeff_evalAtCell (k := k) (r := r) (L := L) (MvPolynomial.X x)
  simp only [evalAtCell, MvPolynomial.aeval_X, matrixCoordinates_one] at h
  exact h

private lemma groundCoordinateSeries_of_ne (x : Coordinate r L) (hx : ∀ l, x ≠ Coordinate.translation l) :
    Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L x =
      subst (fun q => (X (Sum.inl q) : MvPowerSeries (GroupCoordinate r L) k)) (cellCoordinates k r L x) := by
  cases x with
  | translation l => exact absurd rfl (hx l)
  | linear a b => rfl
  | firstTorus => rfl
  | secondTorus => rfl

private lemma ringHom_identityValue {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Coordinate r L) :
    φ (identityValue x) = identityValue x := by
  cases x with
  | linear a b => by_cases h : a = b <;> simp [identityValue, h]
  | firstTorus => simp [identityValue]
  | secondTorus => simp [identityValue]
  | translation l => simp [identityValue]

lemma constantCoeff_groundCoordinateSeries (x : Coordinate r L) : constantCoeff (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L x) = identityValue x := by
  by_cases hx : ∃ l, x = Coordinate.translation l
  · obtain ⟨l, rfl⟩ := hx
    show constantCoeff (X (Sum.inr l) : MvPowerSeries (GroupCoordinate r L) k) = _
    simp [identityValue]
  · simp only [not_exists] at hx
    rw [groundCoordinateSeries_of_ne x hx,
      constantCoeff_subst_of_constantCoeff_eq_zero (fun q => constantCoeff_X _),
      constantCoeff_cellCoordinates_eq]

lemma constantCoeff_coordinateSeries (x : Coordinate r L) : constantCoeff (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) = identityValue x := by
  rw [Desingularization.Functorial.TaylorExpansion.coordinateSeries, constantCoeff_map,
    constantCoeff_groundCoordinateSeries, ringHom_identityValue]

lemma constantCoeff_localExpansion (P : MvPolynomial (Coordinate r L) K) : constantCoeff (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L P) = MvPolynomial.eval identityValue P := by
  have h : (constantCoeff : MvPowerSeries (GroupCoordinate r L) K →+* K).comp
      (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L) = MvPolynomial.eval identityValue := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Desingularization.Functorial.TaylorExpansion.localExpansion]
    · intro x
      simp [Desingularization.Functorial.TaylorExpansion.localExpansion, constantCoeff_coordinateSeries]
  exact RingHom.congr_fun h P

lemma isUnit_localExpansion {Q : MvPolynomial (Coordinate r L) K} (hQ : MvPolynomial.eval identityValue Q ≠ 0) : IsUnit (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L Q) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_localExpansion]
  exact hQ.isUnit

variable (k K r L)

noncomputable def functionExpansion (z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : MvPowerSeries (GroupCoordinate r L) K := Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L) z

variable {k K r L}

variable {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma isEvaluable_action (hA : IsRationalAction ρ α) (f : K) : Desingularization.Functorial.FractionEvaluation.IsEvaluable (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L) (α f) := by
  obtain ⟨P, Q, hQ, hPQ, -⟩ := hA.identity f
  exact ⟨P, Q, isUnit_localExpansion hQ, hPQ⟩

variable (k K r L) in
noncomputable def expansion (hA : IsRationalAction ρ α) : K →ₐ[k] MvPowerSeries (GroupCoordinate r L) K where
  toFun f := Desingularization.Functorial.TaylorExpansion.functionExpansion k K r L (α f)
  map_one' := by rw [map_one, Desingularization.Functorial.TaylorExpansion.functionExpansion, ← map_one (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)), Desingularization.Functorial.FractionEvaluation.evalFraction_algebraMap, map_one]
  map_mul' f g := by rw [map_mul, Desingularization.Functorial.TaylorExpansion.functionExpansion, Desingularization.Functorial.FractionEvaluation.evalFraction_mul _ (Desingularization.Functorial.TaylorExpansion.isEvaluable_action hA f) (Desingularization.Functorial.TaylorExpansion.isEvaluable_action hA g)]; rfl
  map_zero' := by rw [map_zero, Desingularization.Functorial.TaylorExpansion.functionExpansion, ← map_zero (algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)), Desingularization.Functorial.FractionEvaluation.evalFraction_algebraMap, map_zero]
  map_add' f g := by rw [map_add, Desingularization.Functorial.TaylorExpansion.functionExpansion, Desingularization.Functorial.FractionEvaluation.evalFraction_add _ (Desingularization.Functorial.TaylorExpansion.isEvaluable_action hA f) (Desingularization.Functorial.TaylorExpansion.isEvaluable_action hA g)]; rfl
  commutes' c := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K), Desingularization.Functorial.TaylorExpansion.functionExpansion, Desingularization.Functorial.FractionEvaluation.evalFraction_algebraMap, Desingularization.Functorial.TaylorExpansion.localExpansion,
      MvPolynomial.algebraMap_eq, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPowerSeries.algebraMap_apply]

lemma expansion_apply (hA : IsRationalAction ρ α) (f : K) : Desingularization.Functorial.TaylorExpansion.expansion k K r L hA f = Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L) (α f) := rfl

theorem constantCoeff_expansion (hA : IsRationalAction ρ α) (f : K) : constantCoeff (Desingularization.Functorial.TaylorExpansion.expansion k K r L hA f) = f := by
  obtain ⟨P, Q, hQ, hPQ, hev⟩ := hA.identity f
  have hu := isUnit_localExpansion (k := k) hQ
  rw [expansion_apply, evalFraction_eq _ ⟨hu, hPQ⟩, map_mul, map_ring_inverse _ hu,
    constantCoeff_localExpansion, constantCoeff_localExpansion, hev, Ring.inverse_eq_inv]
  field_simp

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

lemma coordinateSeries_subst {τ : Type} {w : GroupCoordinate r L → MvPowerSeries τ k} (hw : ∀ s, constantCoeff (w s) = 0) (x : Coordinate r L) :
    subst (fun s => map (algebraMap k K) (w s)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) = map (algebraMap k K) (subst w (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L x)) := by
  rw [Desingularization.Functorial.TaylorExpansion.coordinateSeries,
    MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hw)]

lemma groundCoordinateSeries_subst_entry {τ : Type} {w : GroupCoordinate r L → MvPowerSeries τ k} (hw : ∀ s, constantCoeff (w s) = 0) (x : Coordinate r L)
    (hx : ∀ l, x ≠ Coordinate.translation l) :
    subst w (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L x) = matrixCoordinates r L (cellChart (cellLetters r) (positionMatrix k r fun q => w (Sum.inl q))) x := by
  have hX : HasSubst (fun q => (X (Sum.inl q) : MvPowerSeries (GroupCoordinate r L) k)) :=
    hasSubst_of_constantCoeff_zero (fun q => constantCoeff_X _)
  have hW : HasSubst w := hasSubst_of_constantCoeff_zero hw
  rw [groundCoordinateSeries_of_ne x hx, subst_comp_subst_apply hX hW]
  simp only [subst_X hW]
  have h := subst_evalAtCell (k := k) (r := r) (L := L) (w := fun q => w (Sum.inl q)) (fun p => hw _)
    (MvPolynomial.X x)
  simp only [evalAtCell, MvPolynomial.aeval_X] at h
  exact h

lemma groundCoordinateSeries_subst_translation {τ : Type} {w : GroupCoordinate r L → MvPowerSeries τ k} (hw : ∀ s, constantCoeff (w s) = 0) (l : Fin L) :
    subst w (Desingularization.Functorial.TaylorExpansion.groundCoordinateSeries k r L (Coordinate.translation l)) = w (Sum.inr l) := by
  show subst w (X (Sum.inr l) : MvPowerSeries (GroupCoordinate r L) k) = _
  exact subst_X (hasSubst_of_constantCoeff_zero hw) _

noncomputable def secondFactorMatrix : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k) :=
  cellChart (cellLetters r) (positionMatrix k r fun q => X (Sum.inr (Sum.inl q)))
noncomputable def firstFactorMatrix : Matrix (Fin (r + 2)) (Fin (r + 2)) (MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k) :=
  cellChart (cellLetters r) (positionMatrix k r fun q => X (Sum.inl (Sum.inl q)))

lemma map_algebraMap_X {σ : Type} (s : σ) : map (algebraMap k K) (X s : MvPowerSeries σ k) = X s := by
  exact MvPowerSeries.map_X _ s

private lemma pairExpansion_X_inl (x : Coordinate r L) :
    Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.X (Sum.inl x)) =
      subst (fun m => (X (Sum.inr m) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K))
        (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) := by
  rw [Desingularization.Functorial.TaylorExpansion.pairExpansion, MvPolynomial.eval₂Hom_X', Sum.elim_inl]

private lemma pairExpansion_X_inr (x : Coordinate r L) :
    Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.X (Sum.inr x)) =
      subst (fun m => (X (Sum.inl m) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K))
        (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) := by
  rw [Desingularization.Functorial.TaylorExpansion.pairExpansion, MvPolynomial.eval₂Hom_X', Sum.elim_inr]

private lemma subst_X_coordinateSeries_entry {τ : Type} [Finite τ] (e : GroupCoordinate r L → τ)
    (x : Coordinate r L) (hx : ∀ l, x ≠ Coordinate.translation l) :
    subst (fun m => (X (e m) : MvPowerSeries τ K)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) =
      map (algebraMap k K) (matrixCoordinates r L
        (cellChart (cellLetters r) (positionMatrix k r fun q => (X (e (Sum.inl q)) : MvPowerSeries τ k))) x) := by
  have h1 : (fun m => (X (e m) : MvPowerSeries τ K)) = fun m => map (algebraMap k K) (X (e m) : MvPowerSeries τ k) :=
    funext fun m => (map_algebraMap_X _).symm
  rw [h1, coordinateSeries_subst (fun _ => constantCoeff_X _) x,
    groundCoordinateSeries_subst_entry (fun _ => constantCoeff_X _) x hx]

private lemma subst_X_coordinateSeries_translation {τ : Type} [Finite τ] (e : GroupCoordinate r L → τ) (l : Fin L) :
    subst (fun m => (X (e m) : MvPowerSeries τ K))
      (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L (Coordinate.translation l)) = X (e (Sum.inr l)) := by
  have h : Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L (Coordinate.translation l) = X (Sum.inr l) :=
    map_algebraMap_X _
  rw [h, subst_X (hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _))]

lemma pairExpansion_inl_entry (x : Coordinate r L) (hx : ∀ l, x ≠ Coordinate.translation l) :
    Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.X (Sum.inl x)) = map (algebraMap k K) (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L)) x) := by
  rw [pairExpansion_X_inl, subst_X_coordinateSeries_entry Sum.inr x hx]
  rfl

lemma pairExpansion_inr_entry (x : Coordinate r L) (hx : ∀ l, x ≠ Coordinate.translation l) :
    Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.X (Sum.inr x)) = map (algebraMap k K) (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.firstFactorMatrix (k := k) (r := r) (L := L)) x) := by
  rw [pairExpansion_X_inr, subst_X_coordinateSeries_entry Sum.inl x hx]
  rfl

lemma pairExpansion_inl_translation (l : Fin L) : Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.X (Sum.inl (Coordinate.translation l))) = X (Sum.inr (Sum.inr l)) := by
  rw [pairExpansion_X_inl, subst_X_coordinateSeries_translation Sum.inr]

lemma pairExpansion_inr_translation (l : Fin L) : Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.X (Sum.inr (Coordinate.translation l))) = X (Sum.inl (Sum.inr l)) := by
  rw [pairExpansion_X_inr, subst_X_coordinateSeries_translation Sum.inl]

lemma pairExpansion_rename_inr (P : MvPolynomial (Coordinate r L) K) :
    Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.rename Sum.inr P) = subst (fun m => (X (Sum.inl m) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K)) (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L P) := by
  have hS : HasSubst (fun m => (X (Sum.inl m) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
  have h : (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L).comp (MvPolynomial.rename Sum.inr).toRingHom =
      (substAlgHom (R := K) hS).toRingHom.comp (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [Desingularization.Functorial.TaylorExpansion.pairExpansion, Desingularization.Functorial.TaylorExpansion.localExpansion]
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
        substAlgHom_apply, pairExpansion_X_inr, Desingularization.Functorial.TaylorExpansion.localExpansion,
        MvPolynomial.eval₂Hom_X']
  have := RingHom.congr_fun h P
  simpa using this

lemma coordinateSeries_subst_groupLaw_entry (ρ : LinearRepresentationData k r L) (x : Coordinate r L) (hx : ∀ l, x ≠ Coordinate.translation l) :
    subst (fun i => map (algebraMap k K) (groupLaw ρ i)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) =
      map (algebraMap k K) (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L) * Desingularization.Functorial.TaylorExpansion.firstFactorMatrix) x) := by
  rw [coordinateSeries_subst (constantCoeff_groupLaw ρ) x, groundCoordinateSeries_subst_entry (constantCoeff_groupLaw ρ) x hx]
  have h := cellChart_positionMatrix_formalLaw (k := k) (r := r)
    (w1 := fun q => (X (Sum.inl (Sum.inl q)) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k))
    (w2 := fun q => X (Sum.inr (Sum.inl q))) (fun _ => constantCoeff_X _) (fun _ => constantCoeff_X _)
  exact congrArg (fun M => map (algebraMap k K) (matrixCoordinates r L M x)) h

lemma carried_secondFactorMatrix : SupportedIn (support (cellLetters r)) ((Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L)) - 1) := by
  exact cellChart_sub_one_supportedIn (isClosedDisjointFamily_cellLetters r) _
lemma carried_firstFactorMatrix : SupportedIn (support (cellLetters r)) ((Desingularization.Functorial.TaylorExpansion.firstFactorMatrix (k := k) (r := r) (L := L)) - 1) := by
  exact cellChart_sub_one_supportedIn (isClosedDisjointFamily_cellLetters r) _

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}
variable {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma toInr_algebraMap (x : MvPolynomial (Coordinate r L) K) :
    toSecondFactor r L K (algebraMap _ (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) x) =
      algebraMap _ (ProductFunctionField r L K) (MvPolynomial.rename (Sum.inr : Coordinate r L → Coordinate r L ⊕ Coordinate r L) x) := by
  rw [toSecondFactor]
  exact IsLocalization.map_eq _ _

lemma isUnit_subst_inl {F : MvPowerSeries (GroupCoordinate r L) K} (h : IsUnit F) :
    IsUnit (subst (fun m => (X (Sum.inl m) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K)) F) := by
  have hS : HasSubst (fun m => (X (Sum.inl m) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
  simpa only [substAlgHom_apply] using h.map (substAlgHom (R := K) hS)

lemma isAdmissibleFraction_toInr {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {a s : MvPolynomial (Coordinate r L) K} (h : Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L) z a s) :
    Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (toSecondFactor r L K z) (MvPolynomial.rename Sum.inr a) (MvPolynomial.rename Sum.inr s) := by
  obtain ⟨hu, hz⟩ := h
  refine ⟨?_, ?_⟩
  · rw [pairExpansion_rename_inr]
    exact isUnit_subst_inl hu
  · have h2 := congrArg (toSecondFactor r L K) hz
    rw [map_mul, toInr_algebraMap, toInr_algebraMap] at h2
    exact h2

lemma evalFraction_toInr {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hz : Desingularization.Functorial.FractionEvaluation.IsEvaluable (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L) z) :
    Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (toSecondFactor r L K z) = subst (fun m => (X (Sum.inl m) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K)) (Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L) z) := by
  obtain ⟨a, s, h⟩ := hz
  have hS : HasSubst (fun m => (X (Sum.inl m) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
  have hinv := map_ring_inverse ((substAlgHom (R := K) hS).toRingHom) h.1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply] at hinv
  rw [evalFraction_eq _ (isAdmissibleFraction_toInr h), evalFraction_eq _ h, pairExpansion_rename_inr,
    pairExpansion_rename_inr, subst_mul hS, hinv]

theorem isEvaluable_extension_and_expansion (hA : IsRationalAction ρ α) (P : MvPolynomial (Coordinate r L) K) :
    Desingularization.Functorial.FractionEvaluation.IsEvaluable (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (extendAlongAction α P) ∧ Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (extendAlongAction α P) = Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom (Desingularization.Functorial.TaylorExpansion.expansion k K r L hA) (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨a', s', h⟩ := isEvaluable_action hA a
    have e1 : extendAlongAction α (MvPolynomial.C a) = toSecondFactor r L K (α a) := by
      simp [extendAlongAction]
    rw [e1]
    refine ⟨⟨_, _, isAdmissibleFraction_toInr h⟩, ?_⟩
    rw [evalFraction_toInr ⟨a', s', h⟩, Desingularization.Functorial.TaylorExpansion.localExpansion,
      MvPolynomial.eval₂Hom_C, flattenMapAlgHom_C, flatten_C_eq, expansion_apply]
    rfl
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · rw [map_add]
      exact IsEvaluable.add _ hp.1 hq.1
    · rw [map_add, evalFraction_add _ hp.1 hq.1, hp.2, hq.2, map_add, map_add]
  | mul_X p x hp =>
    have e1 : extendAlongAction α (MvPolynomial.X x) =
        algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)
          (MvPolynomial.X (Sum.inl x)) := by
      simp [extendAlongAction]
    have hx1 : Desingularization.Functorial.FractionEvaluation.IsEvaluable (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L)
        (extendAlongAction α (MvPolynomial.X x)) := by
      rw [e1]
      exact isEvaluable_algebraMap _ _
    have hx2 : Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L)
        (extendAlongAction α (MvPolynomial.X x)) =
        flattenMapAlgHom (Desingularization.Functorial.TaylorExpansion.expansion k K r L hA)
          (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L (MvPolynomial.X x)) := by
      rw [e1, evalFraction_algebraMap, pairExpansion_X_inl, Desingularization.Functorial.TaylorExpansion.localExpansion,
        MvPolynomial.eval₂Hom_X', Desingularization.Functorial.TaylorExpansion.coordinateSeries, mapSeries_map_algebraMap]
    refine ⟨?_, ?_⟩
    · rw [map_mul]
      exact IsEvaluable.mul _ hp.1 hx1
    · rw [map_mul, evalFraction_mul _ hp.1 hx1, hp.2, hx2, map_mul, map_mul]

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}
variable {ρ : LinearRepresentationData k r L}

lemma inverse_pow_of_isUnit {R : Type*} [CommRing R] {D : R} (hD : IsUnit D) (n : ℕ) :
    Ring.inverse (D ^ n) = Ring.inverse D ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, inverse_mul_of_isUnit (hD.pow n) hD, ih, pow_succ]

lemma pairExpansion_det : Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) =
    map (algebraMap k K) (MvPolynomial.aeval (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (determinant r L k)) := by
  have hent : ∀ x : Coordinate r L, (∀ l, x ≠ Coordinate.translation l) →
      Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.rename Sum.inl (MvPolynomial.X x)) =
        map (algebraMap k K) (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L)) x) :=
    fun x hx => by rw [MvPolynomial.rename_X]; exact pairExpansion_inl_entry x hx
  simp only [determinant, map_mul, MvPolynomial.aeval_X, AlgHom.map_det, RingHom.map_det]
  rw [hent _ (by intro l h; cases h), hent _ (by intro l h; cases h)]
  congr 2
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MvPolynomial.aeval_X]
  exact hent _ (by intro l h; cases h)

private lemma pairExpansion_rename_inl_map (P : MvPolynomial (Coordinate r L) k)
    (hP : ∀ x ∈ P.vars, ∀ l, x ≠ Coordinate.translation l) :
    Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L
        (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (MvPolynomial.map (algebraMap k K) P)) =
      map (algebraMap k K) (MvPolynomial.aeval (matrixCoordinates r L
        (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) P) := by
  let f₁ : MvPolynomial (Coordinate r L) k →+* MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K :=
    (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L).comp
      ((MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L)).toRingHom.comp
        (MvPolynomial.map (algebraMap k K)))
  let f₂ : MvPolynomial (Coordinate r L) k →+* MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) K :=
    (map (algebraMap k K)).comp (MvPolynomial.aeval (matrixCoordinates r L
      (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L)))).toRingHom
  have key : f₁ P = f₂ P := by
    refine MvPolynomial.hom_congr_vars ?_ ?_ rfl
    · ext c : 1
      simp [f₁, f₂, Desingularization.Functorial.TaylorExpansion.pairExpansion, MvPowerSeries.algebraMap_apply, map_C]
    · intro x hx _
      simp only [f₁, f₂, RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, MvPolynomial.aeval_X]
      exact pairExpansion_inl_entry x (hP x hx)
  exact key

lemma pairExpansion_gammaMatrix (l m : Fin L) : Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L)
    (MvPolynomial.map (algebraMap k K) (ρ.matrix l m))) =
    map (algebraMap k K) (MvPolynomial.aeval (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (ρ.matrix l m)) := by
  exact pairExpansion_rename_inl_map _ (ρ.vars_ne_translation l m)

lemma isUnit_det_secondFactorMatrix_ground : IsUnit (MvPolynomial.aeval (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (determinant r L k)) := by
  have h := isUnit_subst_determinantSeries (k := k) (r := r) (L := L)
    (w := fun q => (X (Sum.inr (Sum.inl q)) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k))
    (fun _ => constantCoeff_X _)
  rw [determinantSeries, subst_evalAtCell (fun _ => constantCoeff_X _)] at h
  exact h

lemma subst_secondFactor_gammaMatrix (l m : Fin L) : subst (fun q => (X (Sum.inr (Sum.inl q)) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k))
    (representationSeries k r L ρ l m) = MvPolynomial.aeval (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (ρ.matrix l m) *
      Ring.inverse (MvPolynomial.aeval (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (determinant r L k)) ^ ρ.determinantExponent := by
  rw [subst_representationSeries ρ (fun _ => constantCoeff_X _), determinantSeries,
    subst_evalAtCell (fun _ => constantCoeff_X _), subst_evalAtCell (fun _ => constantCoeff_X _)]
  rfl

lemma isUnit_det_secondFactorMatrix : IsUnit (map (algebraMap k K) (MvPolynomial.aeval (matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (determinant r L k))) := by
  exact isUnit_det_secondFactorMatrix_ground.map _

lemma entry_ne_translation (a b : Fin r) (l : Fin L) : Coordinate.linear (L := L) a b ≠ Coordinate.translation l := by
  intro h
  cases h

private lemma isUnit_pairExpansion_det :
    IsUnit (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K))) := by
  rw [pairExpansion_det]
  exact isUnit_det_secondFactorMatrix

private lemma algebraMap_det_ne_zero (k : Type u) [Field k] [Algebra k K] : algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K) (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) ≠ 0 := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)) :=
    IsFractionRing.injective (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (FractionRing (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K))
  intro h
  have hU := isUnit_pairExpansion_det (k := k) (K := K) (r := r) (L := L)
  have h0 : (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) = 0 := hinj (by rw [h, map_zero])
  rw [h0, map_zero] at hU
  exact not_isUnit_zero hU

private lemma multiplicationMap_translation (l : Fin L) :
    multiplicationMap (K := K) ρ (MvPolynomial.X (Coordinate.translation l)) =
      algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K) (MvPolynomial.X (Sum.inl (Coordinate.translation l)) * (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) ^ ρ.determinantExponent +
      ∑ m, MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (MvPolynomial.map (algebraMap k K) (ρ.matrix l m)) *
        MvPolynomial.X (Sum.inr (Coordinate.translation m))) * (algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K) (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) ^ ρ.determinantExponent)⁻¹ := by
  have hDe := pow_ne_zero ρ.determinantExponent (algebraMap_det_ne_zero (K := K) (r := r) (L := L) k)
  rw [multiplicationMap, MvPolynomial.eval₂Hom_X']
  dsimp only
  simp only [div_eq_mul_inv, map_add, map_mul, map_pow, map_sum]
  rw [add_mul, mul_inv_cancel_right₀ hDe, Finset.sum_mul]

private lemma isAdmissibleFraction_inv_det (n : ℕ) :
    Desingularization.Functorial.FractionEvaluation.IsAdmissibleFraction (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L)
      ((algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K) (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) ^ n)⁻¹) 1 ((MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) ^ n) := by
  have hDe := pow_ne_zero n (algebraMap_det_ne_zero (K := K) (r := r) (L := L) k)
  refine ⟨?_, ?_⟩
  · rw [map_pow]
    exact (isUnit_pairExpansion_det (k := k) (K := K) (r := r) (L := L)).pow _
  · rw [map_pow, map_one]
    exact inv_mul_cancel₀ hDe

private lemma pairExpansion_translation_numerator (l : Fin L) :
    Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L (MvPolynomial.X (Sum.inl (Coordinate.translation l)) * (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) ^ ρ.determinantExponent +
      ∑ m, MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (MvPolynomial.map (algebraMap k K) (ρ.matrix l m)) *
        MvPolynomial.X (Sum.inr (Coordinate.translation m))) =
      X (Sum.inr (Sum.inr l)) * map (algebraMap k K) (MvPolynomial.aeval (matrixCoordinates r L
          (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (determinant r L k)) ^ ρ.determinantExponent +
        ∑ m, map (algebraMap k K) (MvPolynomial.aeval (matrixCoordinates r L
          (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (ρ.matrix l m)) * X (Sum.inl (Sum.inr m)) := by
  rw [map_add, map_mul, map_pow, pairExpansion_inl_translation, pairExpansion_det, map_sum]
  simp only [map_mul, pairExpansion_gammaMatrix, pairExpansion_inr_translation]

private lemma subst_groupLaw_coordinateSeries_translation (l : Fin L) :
    subst (fun i => map (algebraMap k K) (groupLaw ρ i)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L (Coordinate.translation l)) =
      X (Sum.inr (Sum.inr l)) + ∑ m, map (algebraMap k K) (MvPolynomial.aeval (matrixCoordinates r L
          (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (ρ.matrix l m)) *
        Ring.inverse (map (algebraMap k K) (MvPolynomial.aeval (matrixCoordinates r L
          (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L))) (determinant r L k))) ^ ρ.determinantExponent *
        X (Sum.inl (Sum.inr m)) := by
  have hG : HasSubst (fun i => map (algebraMap k K) (groupLaw ρ i)) :=
    hasSubst_of_constantCoeff_zero (fun i => constantCoeff_map_eq_zero (constantCoeff_groupLaw ρ i))
  have hc : Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L (Coordinate.translation l) = X (Sum.inr l) :=
    map_algebraMap_X _
  have hg : groupLaw ρ (Sum.inr l) = X (Sum.inr (Sum.inr l)) + ∑ m, subst (fun q => (X (Sum.inr (Sum.inl q)) :
      MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k)) (representationSeries k r L ρ l m) * X (Sum.inl (Sum.inr m)) := rfl
  have hinv := map_ring_inverse (map (algebraMap k K) : MvPowerSeries (GroupCoordinate r L ⊕ GroupCoordinate r L) k →+* _)
    isUnit_det_secondFactorMatrix_ground
  rw [hc, subst_X hG, hg]
  simp only [subst_secondFactor_gammaMatrix, map_add, map_sum, map_mul, map_pow, map_algebraMap_X, hinv]

private lemma isEvaluable_multiplication_translation (l : Fin L) :
    Desingularization.Functorial.FractionEvaluation.IsEvaluable (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (multiplicationMap (K := K) ρ (MvPolynomial.X (Coordinate.translation l))) ∧ Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (multiplicationMap (K := K) ρ (MvPolynomial.X (Coordinate.translation l))) =
      subst (fun i => map (algebraMap k K) (groupLaw ρ i)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L (Coordinate.translation l)) := by
  have hadm := isAdmissibleFraction_inv_det (k := k) (K := K) (r := r) (L := L) ρ.determinantExponent
  have hnum := isEvaluable_algebraMap (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (MvPolynomial.X (Sum.inl (Coordinate.translation l)) * (MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (determinant r L K)) ^ ρ.determinantExponent +
      ∑ m, MvPolynomial.rename (Sum.inl : Coordinate r L → Coordinate r L ⊕ Coordinate r L) (MvPolynomial.map (algebraMap k K) (ρ.matrix l m)) *
        MvPolynomial.X (Sum.inr (Coordinate.translation m)))
  rw [multiplicationMap_translation]
  refine ⟨IsEvaluable.mul _ hnum ⟨_, _, hadm⟩, ?_⟩
  rw [evalFraction_mul _ hnum ⟨_, _, hadm⟩, evalFraction_algebraMap, evalFraction_eq _ hadm, map_one, one_mul, map_pow,
    inverse_pow_of_isUnit (isUnit_pairExpansion_det (k := k) (K := K) (r := r) (L := L)), pairExpansion_det,
    pairExpansion_translation_numerator, subst_groupLaw_coordinateSeries_translation]
  rw [add_mul, mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ isUnit_det_secondFactorMatrix, one_pow, mul_one, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem isEvaluable_multiplication_coordinate (x : Coordinate r L) :
    Desingularization.Functorial.FractionEvaluation.IsEvaluable (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (multiplicationMap (K := K) ρ (MvPolynomial.X x)) ∧ Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (multiplicationMap (K := K) ρ (MvPolynomial.X x)) =
      subst (fun i => map (algebraMap k K) (groupLaw ρ i)) (Desingularization.Functorial.TaylorExpansion.coordinateSeries k K r L x) := by
  have hS := carried_secondFactorMatrix (k := k) (r := r) (L := L)
  have hF := carried_firstFactorMatrix (k := k) (r := r) (L := L)
  cases x with
  | linear a b =>
    have e1 : multiplicationMap (K := K) ρ (MvPolynomial.X (Coordinate.linear a b)) =
        algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)
          (∑ c, MvPolynomial.X (Sum.inl (Coordinate.linear a c)) * MvPolynomial.X (Sum.inr (Coordinate.linear c b))) := by
      rw [multiplicationMap, MvPolynomial.eval₂Hom_X']
    rw [e1]
    refine ⟨isEvaluable_algebraMap _ _, ?_⟩
    rw [evalFraction_algebraMap, map_sum, coordinateSeries_subst_groupLaw_entry ρ _ (entry_ne_translation a b)]
    simp only [map_mul, pairExpansion_inl_entry _ (entry_ne_translation _ _), pairExpansion_inr_entry _ (entry_ne_translation _ _)]
    have hm : matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L) *
        Desingularization.Functorial.TaylorExpansion.firstFactorMatrix) (Coordinate.linear a b) =
        ∑ c, matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L)) (Coordinate.linear a c) *
          matrixCoordinates r L (Desingularization.Functorial.TaylorExpansion.firstFactorMatrix (k := k) (r := r) (L := L)) (Coordinate.linear c b) := by
      show upperLeftBlock (Desingularization.Functorial.TaylorExpansion.secondFactorMatrix (k := k) (r := r) (L := L) *
        Desingularization.Functorial.TaylorExpansion.firstFactorMatrix) a b = _
      rw [upperLeftBlock_mul hS hF, Matrix.mul_apply]
      rfl
    rw [hm, map_sum]
    simp only [map_mul]
  | firstTorus =>
    have e1 : multiplicationMap (K := K) ρ (MvPolynomial.X (Coordinate.firstTorus : Coordinate r L)) =
        algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)
          (MvPolynomial.X (Sum.inl Coordinate.firstTorus) * MvPolynomial.X (Sum.inr Coordinate.firstTorus)) := by
      rw [multiplicationMap, MvPolynomial.eval₂Hom_X']
    rw [e1]
    refine ⟨isEvaluable_algebraMap _ _, ?_⟩
    rw [evalFraction_algebraMap, map_mul, pairExpansion_inl_entry _ (by intro l h; cases h),
      pairExpansion_inr_entry _ (by intro l h; cases h),
      coordinateSeries_subst_groupLaw_entry ρ _ (by intro l h; cases h), ← map_mul]
    exact congrArg (map (algebraMap k K)) (mul_apply_torus_diagonal hS hF 0).symm
  | secondTorus =>
    have e1 : multiplicationMap (K := K) ρ (MvPolynomial.X (Coordinate.secondTorus : Coordinate r L)) =
        algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K)
          (MvPolynomial.X (Sum.inl Coordinate.secondTorus) * MvPolynomial.X (Sum.inr Coordinate.secondTorus)) := by
      rw [multiplicationMap, MvPolynomial.eval₂Hom_X']
    rw [e1]
    refine ⟨isEvaluable_algebraMap _ _, ?_⟩
    rw [evalFraction_algebraMap, map_mul, pairExpansion_inl_entry _ (by intro l h; cases h),
      pairExpansion_inr_entry _ (by intro l h; cases h),
      coordinateSeries_subst_groupLaw_entry ρ _ (by intro l h; cases h), ← map_mul]
    exact congrArg (map (algebraMap k K)) (mul_apply_torus_diagonal hS hF 1).symm
  | translation l =>
    exact isEvaluable_multiplication_translation l

theorem isEvaluable_multiplication_and_expansion (P : MvPolynomial (Coordinate r L) K) :
    Desingularization.Functorial.FractionEvaluation.IsEvaluable (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (multiplicationMap ρ P) ∧
      Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L) (multiplicationMap ρ P) = subst (fun i => map (algebraMap k K) (groupLaw ρ i)) (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L P) := by
  have hG : HasSubst (fun i => map (algebraMap k K) (groupLaw ρ i)) :=
    hasSubst_of_constantCoeff_zero (fun i => constantCoeff_map_eq_zero (constantCoeff_groupLaw ρ i))
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e1 : multiplicationMap ρ (MvPolynomial.C a) =
        algebraMap (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K) (ProductFunctionField r L K) (MvPolynomial.C a) := by
      rw [multiplicationMap, MvPolynomial.eval₂Hom_C, IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L ⊕ Coordinate r L) K)
        (ProductFunctionField r L K), MvPolynomial.algebraMap_eq]
    rw [e1]
    refine ⟨isEvaluable_algebraMap _ _, ?_⟩
    rw [evalFraction_algebraMap, Desingularization.Functorial.TaylorExpansion.pairExpansion, MvPolynomial.eval₂Hom_C,
      Desingularization.Functorial.TaylorExpansion.localExpansion, MvPolynomial.eval₂Hom_C, subst_C]
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · rw [map_add]
      exact IsEvaluable.add _ hp.1 hq.1
    · rw [map_add, evalFraction_add _ hp.1 hq.1, hp.2, hq.2, map_add, subst_add hG]
  | mul_X p x hp =>
    obtain ⟨hx1, hx2⟩ := isEvaluable_multiplication_coordinate (K := K) (ρ := ρ) x
    refine ⟨?_, ?_⟩
    · rw [map_mul]
      exact IsEvaluable.mul _ hp.1 hx1
    · rw [map_mul, evalFraction_mul _ hp.1 hx1, hp.2, hx2, map_mul, subst_mul hG]
      simp only [Desingularization.Functorial.TaylorExpansion.localExpansion, MvPolynomial.eval₂Hom_X']

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}
variable {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

lemma constantCoeff_mapSeries {σ σ' : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (F : MvPowerSeries σ' K) :
    constantCoeff (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.flattenMapAlgHom τ F) = constantCoeff (τ (constantCoeff F)) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_flattenMapAlgHom, map_zero]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem expansion_mul_law (hA : IsRationalAction ρ α) (f : K) :
    _root_.Desingularization.SemistableReduction.BallPresentations.compExpand (Desingularization.Functorial.TaylorExpansion.expansion k K r L hA) (Desingularization.Functorial.TaylorExpansion.expansion k K r L hA) f =
      subst (fun i => map (algebraMap k K) ((formalGroupLaw k r L ρ).mul i)) (Desingularization.Functorial.TaylorExpansion.expansion k K r L hA f) := by
  obtain ⟨P, Q, hQ, hPQ, -⟩ := hA.identity f
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hQ (map_zero _)
  have hassoc := hA.associativity f P Q hQ0 hPQ
  obtain ⟨hE1, hE1'⟩ := isEvaluable_extension_and_expansion hA P
  obtain ⟨hE2, hE2'⟩ := isEvaluable_extension_and_expansion hA Q
  obtain ⟨hM1, hM1'⟩ := isEvaluable_multiplication_and_expansion (ρ := ρ) P
  obtain ⟨hM2, hM2'⟩ := isEvaluable_multiplication_and_expansion (ρ := ρ) Q
  have key := congrArg (Desingularization.Functorial.FractionEvaluation.evalFraction (Desingularization.Functorial.TaylorExpansion.pairExpansion k K r L)) hassoc
  rw [evalFraction_mul _ hE1 hM2, evalFraction_mul _ hM1 hE2, hE1', hE2', hM1', hM2'] at key
  have hu := isUnit_localExpansion (k := k) hQ
  have hτ : Desingularization.Functorial.TaylorExpansion.expansion k K r L hA f =
      Desingularization.Functorial.TaylorExpansion.localExpansion k K r L P *
        Ring.inverse (Desingularization.Functorial.TaylorExpansion.localExpansion k K r L Q) := by
    rw [expansion_apply]
    exact evalFraction_eq _ ⟨hu, hPQ⟩
  have hG : HasSubst (fun i => map (algebraMap k K) (groupLaw ρ i)) :=
    hasSubst_of_constantCoeff_zero (fun i => constantCoeff_map_eq_zero (constantCoeff_groupLaw ρ i))
  have i1 := map_ring_inverse ((flattenMapAlgHom (Desingularization.Functorial.TaylorExpansion.expansion k K r L hA)).toRingHom) hu
  have i2 := map_ring_inverse ((substAlgHom (R := K) hG).toRingHom) hu
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply] at i1 i2
  have hu1 := hu.map (flattenMapAlgHom (Desingularization.Functorial.TaylorExpansion.expansion k K r L hA))
  show _ = subst (fun i => map (algebraMap k K) (groupLaw ρ i)) _
  rw [compExpand_eq_flattenMapAlgHom, hτ, map_mul, subst_mul hG, i1, i2]
  apply eq_mul_ring_inverse
  · simpa only [substAlgHom_apply] using hu.map (substAlgHom (R := K) hG)
  · rw [mul_right_comm, key, mul_assoc, Ring.mul_inverse_cancel _ hu1, mul_one]

variable (k K r L) in
noncomputable def formalAction (hA : IsRationalAction ρ α) : Desingularization.Functorial.FormalGroupActions.FormalGroupAction (formalGroupLaw k r L ρ) K where
  coaction := Desingularization.Functorial.TaylorExpansion.expansion k K r L hA
  constantCoeff_coaction := Desingularization.Functorial.TaylorExpansion.constantCoeff_expansion hA
  coaction_comp := Desingularization.Functorial.TaylorExpansion.expansion_mul_law hA

end

end Desingularization.Functorial.TaylorExpansion
