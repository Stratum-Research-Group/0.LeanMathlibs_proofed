import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartMapProperties
import Desingularization.FunctorialResolution.JetTubes.FrameLocalization.FramePolynomialEvaluation
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

abbrev baseToFrameChart : powerSubalgebra k Q.baseIdeal q →+* S.FrameChartAlgebra TA g Jm :=
  (S.toFrameChartAlgebra TA g Jm).comp ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C)

abbrev frameChartMatrix : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (S.FrameChartAlgebra TA g Jm) := Matrix.of fun a b => S.frameVariable TA g Jm (Sum.inl (a, b))

abbrev frameScalar : S.FrameChartAlgebra TA g Jm := S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.isUnit_det_map_mul_of_isUnit {P R' : Type u} [CommRing P] [CommRing R'] (φ : P →+* R') {n : ℕ} (N : Matrix (Fin n) (Fin n) P)
    (y : P) (h : IsUnit (φ (N.det * y))) : IsUnit ((Matrix.of fun a b => φ (N a b)).det * φ y) := by
  rw [map_mul, RingHom.map_det] at h
  exact h

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameMatrix_det_mul_scalar_isUnit : IsUnit ((S.frameChartMatrix TA g Jm).det * S.frameScalar TA g Jm) :=
  JetSetup.isUnit_det_map_mul_of_isUnit _ (Matrix.of fun a b => (MvPolynomial.X (Sum.inl (a, b)) : MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)))
    (MvPolynomial.X (Sum.inr (Sum.inl ()))) (IsLocalization.Away.algebraMap_isUnit (S := S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm)))

abbrev frameLiftToAway : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* Localization.Away (S.frameFactor TA g Jm) :=
  FrameLocalization.frameLiftAway S.f (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) rfl (JetSetup.frameMatrix_det_mul_scalar_isUnit S TA g Jm)

abbrev coordinateValuesAway : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → Localization.Away (S.frameFactor TA g Jm) :=
  FrameLocalization.coordinateValues S.M S.f S.coefficientMap (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) rfl (JetSetup.frameMatrix_det_mul_scalar_isUnit S TA g Jm) (S.tubeParameter TA g Jm)
    (fun l => S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) (S.tubeCoordinate TA g Jm)

abbrev coordinateEvalAway : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k →+* Localization.Away (S.frameFactor TA g Jm) :=
  FrameLocalization.coordinateEval S.M S.f S.coefficientMap (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) rfl (JetSetup.frameMatrix_det_mul_scalar_isUnit S TA g Jm) (S.tubeParameter TA g Jm)
    (fun l => S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) (S.tubeCoordinate TA g Jm)

section

variable [IsDomain (S.FrameChartAlgebra TA g Jm)]

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameChartPolyEval_C (c : powerSubalgebra k Q.baseIdeal q) : S.frameChartPolyEval TA g Jm (MvPolynomial.C c) =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.baseToFrameChart TA g Jm c) := MvPolynomial.eval₂Hom_C _ _ _

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameChartPolyEval_X_none : S.frameChartPolyEval TA g Jm (MvPolynomial.X none) =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))) := MvPolynomial.eval₂Hom_X' _ _ _

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameChartPolyEval_X_some (a b : Fin S.jetData.rank) : S.frameChartPolyEval TA g Jm (MvPolynomial.X (some (a, b))) =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameChartMatrix TA g Jm a b) := MvPolynomial.eval₂Hom_X' _ _ _

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.false_of_isUnit_map_mul_of_map_eq_zero {P F : Type u} [CommRing P] [CommRing F] [Nontrivial F] (φ : P →+* F) (x y : P)
    (h : IsUnit (φ (x * y))) (hy : φ y = 0) : False := by
  rw [map_mul, hy, mul_zero] at h
  exact not_isUnit_zero h

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameFactor_ne_zero_of_isUnit (hu : S.FrameDenominatorIsUnit TA g Jm) : S.frameFactor TA g Jm ≠ 0 := by
  intro h
  have h' : S.baseToFrameChart TA g Jm S.f = 0 := h
  exact JetSetup.false_of_isUnit_map_mul_of_map_eq_zero (S.frameChartPolyEval TA g Jm) _ _ hu ((JetSetup.frameChartPolyEval_C S TA g Jm S.f).trans
    ((congrArg (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) h').trans (map_zero _)))

variable (hf : S.frameFactor TA g Jm ≠ 0)
include hf

def frameFactorAwayToField : Localization.Away (S.frameFactor TA g Jm) →+* S.FrameChartField TA g Jm :=
  (S.awayToFractionField TA g Jm hf : Localization.Away (S.frameFactor TA g Jm) →+* S.FrameChartField TA g Jm)

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameFactorAwayToField_algebraMap (b : S.FrameChartAlgebra TA g Jm) : S.frameFactorAwayToField TA g Jm hf (algebraMap _ _ b) = algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) b :=
  S.awayToFractionField_algebraMap TA g Jm hf b

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameChartPolyEval_X_eq_away (o : Option (Fin S.jetData.rank × Fin S.jetData.rank)) : S.frameChartPolyEval TA g Jm (MvPolynomial.X o) =
    S.frameFactorAwayToField TA g Jm hf (FrameLocalization.framePolyEval (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) (S.frameFactor TA g Jm) (MvPolynomial.X o)) := by
  rcases o with _ | ⟨a, b⟩
  · exact (JetSetup.frameChartPolyEval_X_none S TA g Jm).trans ((JetSetup.frameFactorAwayToField_algebraMap S TA g Jm hf (S.frameScalar TA g Jm)).symm.trans
      (congrArg (S.frameFactorAwayToField TA g Jm hf) (FrameLocalization.framePolyEval_X_none (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm)).symm))
  · exact (JetSetup.frameChartPolyEval_X_some S TA g Jm a b).trans ((JetSetup.frameFactorAwayToField_algebraMap S TA g Jm hf (S.frameChartMatrix TA g Jm a b)).symm.trans
      (congrArg (S.frameFactorAwayToField TA g Jm hf) (FrameLocalization.framePolyEval_X_some (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) a b).symm))

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameChartPolyEval_eq_away (x : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) : S.frameChartPolyEval TA g Jm x =
    S.frameFactorAwayToField TA g Jm hf (FrameLocalization.framePolyEval (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) (S.frameFactor TA g Jm) x) :=
  FrameLocalization.mvPolynomial_eval_eq_comp_of_C_X (S.frameChartPolyEval TA g Jm) (FrameLocalization.framePolyEval (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) (S.frameFactor TA g Jm))
    (S.frameFactorAwayToField TA g Jm hf)
    (fun c => (JetSetup.frameChartPolyEval_C S TA g Jm c).trans ((JetSetup.frameFactorAwayToField_algebraMap S TA g Jm hf (S.baseToFrameChart TA g Jm c)).symm.trans
      (congrArg (S.frameFactorAwayToField TA g Jm hf) (FrameLocalization.framePolyEval_C (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) c).symm)))
    (JetSetup.frameChartPolyEval_X_eq_away S TA g Jm hf) x

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frame_denominator_isUnit : S.FrameDenominatorIsUnit TA g Jm := by
  have h := (FrameLocalization.framePolyEval_den_isUnit (fS := S.f) (σ := S.baseToFrameChart TA g Jm) rfl (JetSetup.frameMatrix_det_mul_scalar_isUnit S TA g Jm)).map (S.frameFactorAwayToField TA g Jm hf)
  exact (congrArg IsUnit (JetSetup.frameChartPolyEval_eq_away S TA g Jm hf (FrameLocalization.frameDenominator (r := S.jetData.rank) S.f))).mpr h

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameChartField_algebraMap_scalar (x : k) : algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (algebraMap k (S.FrameChartAlgebra TA g Jm) x) =
    algebraMap k (S.FrameChartField TA g Jm) x := (IsScalarTower.algebraMap_apply k (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) x).symm

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameChartRingLift_algebraMap (hu : S.FrameDenominatorIsUnit TA g Jm) (z : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) :
    S.frameChartRingLift TA g Jm hu (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) z) = S.frameChartPolyEval TA g Jm z :=
  IsLocalization.Away.lift_eq _ _ _

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.coordinatePolyMap_eq_away (hu : S.FrameDenominatorIsUnit TA g Jm) (x : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    S.coordinatePolyMap TA g Jm hu x = S.frameFactorAwayToField TA g Jm hf (S.coordinateEvalAway TA g Jm x) :=
  FrameLocalization.coordinateEval_map_apply S.M S.f S.coefficientMap (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) rfl (JetSetup.frameMatrix_det_mul_scalar_isUnit S TA g Jm) (S.tubeParameter TA g Jm)
        (fun l => S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) (S.tubeCoordinate TA g Jm) (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) (JetSetup.frameChartField_algebraMap_scalar S TA g Jm hf)
    (S.frameFactorAwayToField TA g Jm hf) (JetSetup.frameFactorAwayToField_algebraMap S TA g Jm hf) (S.coordinatePolyMap TA g Jm hu) (fun v =>
      (MvPolynomial.aeval_X _ v).trans (FrameLocalization.coordinateValues_map S.M S.f S.coefficientMap (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) rfl (JetSetup.frameMatrix_det_mul_scalar_isUnit S TA g Jm) (S.tubeParameter TA g Jm)
        (fun l => S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) (S.tubeCoordinate TA g Jm)
        (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) (S.frameFactorAwayToField TA g Jm hf) (JetSetup.frameFactorAwayToField_algebraMap S TA g Jm hf)
        (S.frameChartRingLift TA g Jm hu)
        (fun c => (JetSetup.frameChartRingLift_algebraMap S TA g Jm hf hu _).trans (JetSetup.frameChartPolyEval_C S TA g Jm c))
        ((JetSetup.frameChartRingLift_algebraMap S TA g Jm hf hu _).trans (JetSetup.frameChartPolyEval_X_none S TA g Jm))
        (fun a b => (JetSetup.frameChartRingLift_algebraMap S TA g Jm hf hu _).trans (JetSetup.frameChartPolyEval_X_some S TA g Jm a b)) v).symm) x

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.coordinatePolyMap_X_eq_away (hu : S.FrameDenominatorIsUnit TA g Jm) (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) :
    S.coordinatePolyMap TA g Jm hu (MvPolynomial.X v) = S.frameFactorAwayToField TA g Jm hf (S.coordinateValuesAway TA g Jm v) :=
  (JetSetup.coordinatePolyMap_eq_away S TA g Jm hf hu (MvPolynomial.X v)).trans
    (congrArg (S.frameFactorAwayToField TA g Jm hf) (FrameLocalization.coordinateEval_X S.M S.f S.coefficientMap (S.baseToFrameChart TA g Jm) (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) rfl (JetSetup.frameMatrix_det_mul_scalar_isUnit S TA g Jm) (S.tubeParameter TA g Jm)
        (fun l => S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) (S.tubeCoordinate TA g Jm) v))

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.coordinatePolyMap_injective_of_away (hu : S.FrameDenominatorIsUnit TA g Jm) (h0 : Function.Injective (S.coordinateEvalAway TA g Jm)) :
    Function.Injective (S.coordinatePolyMap TA g Jm hu) := fun x y hxy =>
  h0 (S.awayToFractionField_injective TA g Jm hf ((JetSetup.coordinatePolyMap_eq_away S TA g Jm hf hu x).symm.trans
    (hxy.trans (JetSetup.coordinatePolyMap_eq_away S TA g Jm hf hu y))))

end

section

variable [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.coordinateFieldMap_coordinate_eq_poly (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : S.coordinateFieldMap TA g Jm hu hinj (S.ambientCoordinate v) = S.coordinatePolyMap TA g Jm hu (MvPolynomial.X v) :=
  IsFractionRing.lift_algebraMap hinj (MvPolynomial.X v)

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.subalgebraToLocalization_spec (R : Subalgebra k S.AmbientFunctionField) {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0)
    (hR : ∀ x ∈ R, S.coordinateFieldMap TA g Jm hu hinj x ∈ (S.awayToFractionField TA g Jm hs).range) (x : R) :
    S.awayToFractionField TA g Jm hs (S.subalgebraToLocalization TA g Jm hu hinj R hs hR x) = S.coordinateFieldMap TA g Jm hu hinj x := by
  have h := (AlgEquiv.ofInjective (S.awayToFractionField TA g Jm hs) (S.awayToFractionField_injective TA g Jm hs)).apply_symm_apply
    ((((S.coordinateFieldMap TA g Jm hu hinj).comp R.val).codRestrict _ (fun x => hR x x.2)) x)
  have h2 := congrArg Subtype.val h
  exact (AlgEquiv.ofInjective_apply (S.awayToFractionField TA g Jm hs) (S.awayToFractionField_injective TA g Jm hs) _).symm.trans h2

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
