import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameChartMatrices
import Desingularization.FunctorialResolution.JetTubes.FrameLocalization.InjectivityOfEvaluation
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

variable (i j) in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tube_ring_isDomain : IsDomain (S.TubeRing i j) := by
  unfold JetSetup.TubeRing
  exact IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)))

attribute [local instance] JetSetup.tube_ring_isDomain

variable (i j) in
lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tube_algebraMap_injective : Function.Injective (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)) := by
  unfold JetSetup.TubeRing
  exact IsLocalization.injective (M := Submonoid.powers ((MvPolynomial.X (some i) * MvPolynomial.X (some j) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)))

variable (i j) in
abbrev TubeFractionField : Type u := FractionRing (S.TubeRing i j)

variable (i j) in
abbrev GenericPolyRing : Type u := MvPolynomial (Fin S.L ⊕ Fin S.jetData.rank) (S.TubeFractionField i j)

variable (i j) in
abbrev GenericPolyField : Type u := FractionRing (S.GenericPolyRing i j)

variable (i j) in
def genericTubeMap : S.TubeRing i j →+* S.GenericPolyField i j :=
  (algebraMap (S.GenericPolyRing i j) (S.GenericPolyField i j)).comp (MvPolynomial.C.comp (algebraMap (S.TubeRing i j) (S.TubeFractionField i j)))

variable (i j) in
lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.genericTubeMap_injective : Function.Injective (S.genericTubeMap i j) := by
  unfold JetSetup.genericTubeMap
  rw [RingHom.coe_comp, RingHom.coe_comp]
  exact (IsFractionRing.injective _ _).comp ((MvPolynomial.C_injective _ _).comp (IsFractionRing.injective _ _))

variable (i j) in
def genericVariable (w : Fin S.L ⊕ Fin S.jetData.rank) : S.GenericPolyField i j := algebraMap (S.GenericPolyRing i j) (S.GenericPolyField i j) (MvPolynomial.X w)

variable (i j) in
def genericTubeCoordinate (b : Fin S.jetData.rank) : S.GenericPolyField i j := S.genericTubeMap i j (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some b)))

variable (i j) in
def genericDiagonal (b : Fin S.jetData.rank) : S.GenericPolyField i j := S.genericVariable i j (Sum.inr b) / S.genericTubeCoordinate i j b

variable (i j) in
lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.genericTubeCoordinate_ne_zero (b : Fin S.jetData.rank) : S.genericTubeCoordinate i j b ≠ 0 := by
  unfold JetSetup.genericTubeCoordinate
  rw [map_ne_zero_iff _ (JetSetup.genericTubeMap_injective S i j), map_ne_zero_iff _ (JetSetup.tube_algebraMap_injective S i j)]
  exact MvPolynomial.X_ne_zero _

variable (i j) in
lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.genericDiagonal_ne_zero (b : Fin S.jetData.rank) : S.genericDiagonal i j b ≠ 0 := by
  refine div_ne_zero ?_ (JetSetup.genericTubeCoordinate_ne_zero S i j b)
  unfold JetSetup.genericVariable
  rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  exact MvPolynomial.X_ne_zero _

variable (i j) in
abbrev genericBaseMap : powerSubalgebra k Q.baseIdeal q →+* S.GenericPolyField i j := (S.genericTubeMap i j).comp ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C)

private lemma base_f_ne_zero : S.f ≠ 0 := by
  intro h
  have hu := S.isUnit_jetLift_f
  rw [h, map_zero] at hu
  have h01 : (0 : A) = 1 := isUnit_zero_iff.mp hu
  have h10 : (1 : powerSubalgebra k Q.baseIdeal q) = 0 := by
    apply Subtype.ext
    show (1 : A ⧸ Q.baseIdeal) = 0
    rw [← map_one (Ideal.Quotient.mk Q.baseIdeal), ← h01, map_zero]
  exact one_ne_zero h10

variable (i j) in
lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.generic_base_f_ne_zero : S.genericBaseMap i j S.f ≠ 0 := by
  show S.genericTubeMap i j (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f)) ≠ 0
  rw [map_ne_zero_iff _ (JetSetup.genericTubeMap_injective S i j), map_ne_zero_iff _ (JetSetup.tube_algebraMap_injective S i j), Ne, MvPolynomial.C_eq_zero]
  exact base_f_ne_zero S

variable (i j) in
abbrev genericFrameLift : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* S.GenericPolyField i j :=
  FrameLocalization.frameLiftField S.f (S.genericBaseMap i j) (S.genericDiagonal i j) (JetSetup.genericDiagonal_ne_zero S i j) (JetSetup.generic_base_f_ne_zero S i j)

def genericParameter : S.GenericPolyField i j := S.genericTubeMap i j TA.embeddingData.parameter

def genericOffset (l : Fin S.L) : S.GenericPolyField i j := (S.genericVariable i j (Sum.inl l) - S.genericFrameLift i j (S.coefficientMap (MvPolynomial.X l))) / S.genericParameter TA ^ S.M

section

variable (he : TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0)

def genericAwayMap : Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm) →+* S.GenericPolyField i j :=
  IsLocalization.Away.lift _ (g := S.genericTubeMap i j) (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (S.genericTubeMap i j) (JetSetup.genericTubeMap_injective S i j)).mpr he))

def genericFramePolyMap : MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm) →+* S.GenericPolyField i j :=
  MvPolynomial.eval₂Hom ((S.genericAwayMap TA g Jm he).comp (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm).val.toRingHom)
    (Sum.elim (fun ab => Matrix.diagonal (S.genericDiagonal i j) ab.1 ab.2) (Sum.elim (fun _ => 1) (S.genericOffset TA)))

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.isUnit_det_map_mul_iff {P R' : Type u} [CommRing P] [CommRing R'] (φ : P →+* R') {n : ℕ}
    (N : Matrix (Fin n) (Fin n) P) (y : P) :
    IsUnit ((Matrix.of fun a b => φ (N a b)).det * φ y) ↔ IsUnit (φ (N.det * y)) := by
  have hN : (Matrix.of fun a b => φ (N a b)) = φ.mapMatrix N := rfl
  rw [hN, ← RingHom.map_det, ← map_mul]

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.genericFramePolyMap_det_isUnit : IsUnit (S.genericFramePolyMap TA g Jm he (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))) := by
  have hD := JetSetup.genericDiagonal_ne_zero S i j
  rw [JetSetup.frameDeterminant.eq_1, map_mul, RingHom.map_det]
  refine isUnit_iff_ne_zero.mpr (mul_ne_zero ?_ ?_)
  · have hM : (S.genericFramePolyMap TA g Jm he).mapMatrix (Matrix.of fun a b => MvPolynomial.X (Sum.inl (a, b))) = Matrix.diagonal (S.genericDiagonal i j) := by
      ext a b
      simp [JetSetup.genericFramePolyMap]
    rw [hM, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hD a
  · simp [JetSetup.genericFramePolyMap]

def genericFrameChartMap : S.FrameChartAlgebra TA g Jm →+* S.GenericPolyField i j := IsLocalization.Away.lift (S.frameDeterminant (S.TubeChartAlgebra TA g Jm)) (JetSetup.genericFramePolyMap_det_isUnit S TA g Jm he)

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.genericFrameChartMap_toFrameChartAlgebra (x : S.TubeRing i j) : S.genericFrameChartMap TA g Jm he (S.toFrameChartAlgebra TA g Jm x) = S.genericTubeMap i j x := by
  simp [JetSetup.genericFrameChartMap, JetSetup.genericFramePolyMap, JetSetup.genericAwayMap]

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.genericFrameChartMap_frameVariable (z : S.FrameVariables) : S.genericFrameChartMap TA g Jm he (S.frameVariable TA g Jm z) =
    Sum.elim (fun ab => Matrix.diagonal (S.genericDiagonal i j) ab.1 ab.2) (Sum.elim (fun _ => 1) (S.genericOffset TA)) z := by
  simp only [JetSetup.genericFrameChartMap, JetSetup.frameVariable, IsLocalization.Away.lift_eq, JetSetup.genericFramePolyMap, MvPolynomial.eval₂Hom_X']

end

def genericCoordinatePolyMap : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k →+* S.GenericPolyRing i j :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k (S.TubeFractionField i j)))
    (Sum.elim (fun l => MvPolynomial.X (Sum.inl l)) (Sum.elim (fun _ => MvPolynomial.C
      (algebraMap (S.TubeRing i j) (S.TubeFractionField i j) TA.embeddingData.parameter)) (fun b => MvPolynomial.X (Sum.inr b))))

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.parameter_eval_injective : Function.Injective (MvPolynomial.eval₂Hom (algebraMap k (S.TubeFractionField i j))
    (fun _ : Unit => algebraMap (S.TubeRing i j) (S.TubeFractionField i j) TA.embeddingData.parameter)) := by
  have key : (MvPolynomial.eval₂Hom (algebraMap k (S.TubeFractionField i j)) (fun _ : Unit => algebraMap (S.TubeRing i j) (S.TubeFractionField i j) TA.embeddingData.parameter)) =
      ((algebraMap (S.TubeRing i j) (S.TubeFractionField i j)).comp (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j))).comp
        ((MvPolynomial.rename (fun _ : Unit => (none : Option (Fin S.jetData.rank)))).toRingHom.comp (MvPolynomial.map (algebraMap k (powerSubalgebra k Q.baseIdeal q)))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [IsScalarTower.algebraMap_apply k (S.TubeRing i j) (S.TubeFractionField i j)]
      try rfl
    · intro u
      simp [TA.embeddingData_parameter]
  rw [key, RingHom.coe_comp, RingHom.coe_comp, RingHom.coe_comp]
  exact ((IsFractionRing.injective _ _).comp (JetSetup.tube_algebraMap_injective S i j)).comp
    ((MvPolynomial.rename_injective _ (fun _ _ _ => rfl)).comp (MvPolynomial.map_injective _ (algebraMap k _).injective))

section

variable (he : TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0)
include he

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.genericParameter_ne_zero : S.genericParameter TA ≠ 0 := by
  unfold JetSetup.genericParameter
  rw [map_ne_zero_iff _ (JetSetup.genericTubeMap_injective S i j)]
  exact left_ne_zero_of_mul he

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.coordinateEvalAway_injective : Function.Injective (S.coordinateEvalAway TA g Jm) := by
  have hD := JetSetup.genericDiagonal_ne_zero S i j
  have hfι := JetSetup.generic_base_f_ne_zero S i j
  have ht := JetSetup.genericParameter_ne_zero S TA g Jm he
  refine FrameLocalization.coordinateEval_injective_of_diagonal_specialization S.M S.f S.coefficientMap (S.baseToFrameChart TA g Jm)
    (S.frameChartMatrix TA g Jm) (S.frameScalar TA g Jm) rfl (JetSetup.frameMatrix_det_mul_scalar_isUnit S TA g Jm) (S.tubeParameter TA g Jm)
    (fun l => S.frameVariable TA g Jm (Sum.inr (Sum.inr l))) (S.tubeCoordinate TA g Jm)
    (S.genericFrameChartMap TA g Jm he) (S.genericBaseMap i j) ?_ (S.genericDiagonal i j) hD hfι ?_ ?_ (S.genericParameter TA) ?_
    (S.genericOffset TA) ?_ (S.genericTubeCoordinate i j) ?_ ((algebraMap (S.GenericPolyRing i j) (S.GenericPolyField i j)).comp (S.genericCoordinatePolyMap TA))
    ?_ ?_ ?_ ?_ ?_
  · intro c
    exact JetSetup.genericFrameChartMap_toFrameChartAlgebra S TA g Jm he _
  · intro a b
    exact JetSetup.genericFrameChartMap_frameVariable S TA g Jm he (Sum.inl (a, b))
  · exact JetSetup.genericFrameChartMap_frameVariable S TA g Jm he (Sum.inr (Sum.inl ()))
  · unfold JetSetup.genericParameter
    exact JetSetup.genericFrameChartMap_toFrameChartAlgebra S TA g Jm he _
  · intro l
    exact JetSetup.genericFrameChartMap_frameVariable S TA g Jm he (Sum.inr (Sum.inr l))
  · intro a
    unfold JetSetup.genericTubeCoordinate
    exact JetSetup.genericFrameChartMap_toFrameChartAlgebra S TA g Jm he _
  · intro x
    refine Eq.trans ?_ (JetSetup.genericFrameChartMap_toFrameChartAlgebra S TA g Jm he (algebraMap k (S.TubeRing i j) x)).symm
    simp [JetSetup.genericCoordinatePolyMap, JetSetup.genericTubeMap, IsScalarTower.algebraMap_apply k (S.TubeRing i j) (S.TubeFractionField i j)]
  · intro l'
    have hc := FrameLocalization.add_pow_mul_sub_div (S.genericFrameLift i j (S.coefficientMap (MvPolynomial.X l')))
      (S.genericVariable i j (Sum.inl l')) (S.genericParameter TA) S.M ht
    rw [JetSetup.genericOffset]
    refine Eq.trans ?_ hc.symm
    simp [JetSetup.genericCoordinatePolyMap, JetSetup.genericVariable]
  · simp [JetSetup.genericCoordinatePolyMap, JetSetup.genericParameter, JetSetup.genericTubeMap]
  · intro b
    rw [JetSetup.genericDiagonal, FrameLocalization.mul_div_cancel_of_ne_zero _ _ (JetSetup.genericTubeCoordinate_ne_zero S i j b)]
    simp [JetSetup.genericCoordinatePolyMap, JetSetup.genericVariable]
  · rw [RingHom.coe_comp]
    unfold JetSetup.genericCoordinatePolyMap
    exact (IsFractionRing.injective _ _).comp (FrameLocalization.eval_injective_of_parameter_injective _ (JetSetup.parameter_eval_injective S TA))

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.frameFactor_ne_zero : S.frameFactor TA g Jm ≠ 0 := by
  intro h0
  have h1 := congrArg (S.genericFrameChartMap TA g Jm he) h0
  rw [map_zero] at h1
  exact JetSetup.generic_base_f_ne_zero S i j ((JetSetup.genericFrameChartMap_toFrameChartAlgebra S TA g Jm he
    (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f))).symm.trans h1)

end

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeParameter_mul_delta_ne_zero [IsDomain (S.FrameChartAlgebra TA g Jm)] : TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm ≠ 0 := by
  intro h0
  have h1 : Subsingleton (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm))
      (by rw [h0]; exact Submonoid.mem_powers _)
  have h2 : Subsingleton (S.TubeChartAlgebra TA g Jm) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have h3 : Subsingleton (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) := FrameLocalization.mvPolynomial_subsingleton
  have h4 : Subsingleton (S.FrameChartAlgebra TA g Jm) := FrameLocalization.subsingleton_of_isLocalization (Submonoid.powers (S.frameDeterminant (S.TubeChartAlgebra TA g Jm)))
  exact not_subsingleton _ h4

theorem coordinate_map_injective : S.CoordinateMapInjective := by
  unfold JetSetup.CoordinateMapInjective
  intro i j a' b' h₁ h₂ TA g Jm _ hdom
  haveI := hdom
  have he := JetSetup.tubeParameter_mul_delta_ne_zero S TA g Jm
  have hf := JetSetup.frameFactor_ne_zero S TA g Jm he
  exact ⟨JetSetup.frame_denominator_isUnit S TA g Jm hf,
    JetSetup.coordinatePolyMap_injective_of_away S TA g Jm hf _ (JetSetup.coordinateEvalAway_injective S TA g Jm he)⟩

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
