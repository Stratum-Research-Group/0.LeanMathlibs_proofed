import Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.LevelIdeals
import Desingularization.FunctorialResolution.FormalTubes.TubeChartConditions
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
variable {κ : Type u} [Field κ] [Algebra k κ]

def identityValues : Option (Fin S.jetData.rank × Fin S.jetData.rank) → HahnRing κ := fun o => match o with
  | none => 1
  | some ij => if ij.1 = ij.2 then 1 else 0

abbrev denominator : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q) :=
  MvPolynomial.X none *
    (Matrix.of fun i j : Fin S.jetData.rank => (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank))
      (powerSubalgebra k Q.baseIdeal q))).det * MvPolynomial.C S.f

theorem eval_denominator (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) : MvPolynomial.eval₂Hom σ0 (identityValues S) (denominator S) = σ0 S.f := by
  have hm : (MvPolynomial.eval₂Hom σ0 (identityValues S)).mapMatrix
      (Matrix.of fun i j : Fin S.jetData.rank => (MvPolynomial.X (some (i, j)) :
        MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))) = 1 := by
    ext i j
    simp [identityValues, Matrix.one_apply]
  rw [denominator, map_mul, map_mul, RingHom.map_det, hm, Matrix.det_one, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C]
  simp [identityValues]

def fractionEval (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (hf : IsUnit (σ0 S.f)) : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* HahnRing κ :=
  IsLocalization.Away.lift (denominator S) (g := MvPolynomial.eval₂Hom σ0 (identityValues S)) (by rw [eval_denominator]; exact hf)

theorem fractionEval_algebraMap (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (hf : IsUnit (σ0 S.f)) (p) :
    fractionEval S σ0 hf (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) p) = MvPolynomial.eval₂Hom σ0 (identityValues S) p := by
  unfold fractionEval
  exact IsLocalization.Away.lift_eq _ _ p

def basePointValues (t : HahnRing κ) (x : Fin S.jetData.rank → HahnRing κ) : Option (Fin S.L ⊕ Fin S.jetData.rank) → HahnRing κ := fun o => match o with
  | none => t
  | some (Sum.inl _) => 0
  | some (Sum.inr j) => x j

def basePoint (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (hf : IsUnit (σ0 S.f))
    (hk : ∀ c : k, σ0 (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (HahnRing κ) c) (t : HahnRing κ) (x : Fin S.jetData.rank → HahnRing κ) :
    S.ParameterRing →ₐ[k] HahnRing κ :=
  { MvPolynomial.eval₂Hom (fractionEval S σ0 hf) (basePointValues S t x) with
    commutes' := fun c => by
      show MvPolynomial.eval₂Hom (fractionEval S σ0 hf) (basePointValues S t x) (algebraMap k S.ParameterRing c) = _
      rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C,
        IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)),
        fractionEval_algebraMap, MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C, hk] }

variable (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (hf : IsUnit (σ0 S.f))
  (hk : ∀ c : k, σ0 (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (HahnRing κ) c) (t : HahnRing κ) (x : Fin S.jetData.rank → HahnRing κ)

private theorem basePoint_apply (p : S.ParameterRing) :
    basePoint S σ0 hf hk t x p = MvPolynomial.eval₂Hom (fractionEval S σ0 hf) (basePointValues S t x) p := rfl

private theorem basePoint_X (o : Option (Fin S.L ⊕ Fin S.jetData.rank)) :
    basePoint S σ0 hf hk t x (MvPolynomial.X o) = basePointValues S t x o := by
  rw [basePoint_apply, MvPolynomial.eval₂Hom_X']

private theorem basePoint_ofFraction_algebraMap (p) :
    basePoint S σ0 hf hk t x (S.ofFraction (algebraMap _
      (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) p)) =
      MvPolynomial.eval₂Hom σ0 (identityValues S) p := by
  rw [JetSetup.ofFraction.eq_1, basePoint_apply, MvPolynomial.eval₂Hom_C, fractionEval_algebraMap]

theorem basePoint_C (z) : basePoint S σ0 hf hk t x (MvPolynomial.C z) = fractionEval S σ0 hf z := by
  rw [basePoint_apply, MvPolynomial.eval₂Hom_C]

theorem baseMap_basePoint (c) : S.baseMap (basePoint S σ0 hf hk t x) c = σ0 c := by
  rw [JetSetup.baseMap.eq_1, AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq, basePoint_C,
    IsScalarTower.algebraMap_apply (powerSubalgebra k Q.baseIdeal q)
      (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)),
    fractionEval_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]

theorem groupMatrix_basePoint : S.groupMatrix (basePoint S σ0 hf hk t x) = 1 := by
  ext i j
  rw [JetSetup.groupMatrix.eq_1, Matrix.of_apply, basePoint_ofFraction_algebraMap, MvPolynomial.eval₂Hom_X',
    Matrix.one_apply]
  rfl

theorem lValue_basePoint : S.frameParameterValue (basePoint S σ0 hf hk t x) = 1 := by
  rw [JetSetup.frameParameterValue.eq_1, basePoint_ofFraction_algebraMap, MvPolynomial.eval₂Hom_X']
  rfl

theorem aValues_basePoint (l) : S.aValues (basePoint S σ0 hf hk t x) l = 0 := by
  rw [JetSetup.aValues.eq_1, basePoint_X]
  rfl

theorem tValue_basePoint : S.tValue (basePoint S σ0 hf hk t x) = t := by
  rw [JetSetup.tValue.eq_1, basePoint_X]
  rfl

theorem xValues_basePoint : S.xValues (basePoint S σ0 hf hk t x) = x := by
  funext j
  rw [JetSetup.xValues.eq_1, basePoint_X]
  rfl

theorem coefficientMapValues_basePoint (l) : S.coefficientMapValues (basePoint S σ0 hf hk t x) l =
    MvPolynomial.eval₂ σ0 (fun ij => if ij.1 = ij.2 then 1 else 0) (S.κ l) := by
  have hc : S.coefficientMap (MvPolynomial.X l) = orbitCoordinateValue S.f S.κ S.N l := S.quotient.2.2.2.1 l
  have hu : fractionEval S σ0 hf
      ((algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
          (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f))
        (MvPolynomial.X none * MvPolynomial.C S.f) *
        IsLocalization.Away.invSelf (denominator S)) = 1 := by
    have he : fractionEval S σ0 hf ((algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
        (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f))
          (MvPolynomial.X none * MvPolynomial.C S.f)) =
        fractionEval S σ0 hf (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
          (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (denominator S)) := by
      rw [fractionEval_algebraMap, fractionEval_algebraMap, eval_denominator, map_mul,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
      simp [identityValues]
    rw [map_mul, he, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [JetSetup.coefficientMapValues.eq_1, JetSetup.ofFraction.eq_1, basePoint_C, hc, orbitCoordinateValue.eq_1,
    map_mul, map_pow, hu, one_pow, mul_one, fractionEval_algebraMap, map_mul, MvPolynomial.eval₂Hom_X',
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  simp only [identityValues, one_mul]
  rfl

theorem pointValues_basePoint : S.pointValues (basePoint S σ0 hf hk t x) =
    Sum.elim (fun l => MvPolynomial.eval₂ σ0 (fun ij => if ij.1 = ij.2 then 1 else 0) (S.κ l))
      (Sum.elim (fun _ => t) x) := by
  rw [JetSetup.pointValues.eq_1]
  congr 1
  · funext l
    rw [JetSetup.constantValues.eq_1, coefficientMapValues_basePoint, aValues_basePoint, mul_zero, add_zero]
  · rw [tValue_basePoint, xValues_basePoint]

end

end Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints
