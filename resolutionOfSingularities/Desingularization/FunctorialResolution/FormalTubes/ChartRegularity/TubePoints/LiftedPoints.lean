import Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.BasePoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartFittingIdeals.ChartFittingIdeals
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
variable {κ : Type u} [Field κ] [Algebra k κ]

def matrixVariableValues (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) (l : HahnRing κ) : Option (Fin S.jetData.rank × Fin S.jetData.rank) → HahnRing κ :=
  fun o => match o with
  | none => l
  | some ij => G ij.1 ij.2

theorem eval_denominator (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) (l : HahnRing κ) :
    MvPolynomial.eval₂Hom σ0 (matrixVariableValues S G l) (TubeChartPoints.denominator S) = l * G.det * σ0 S.f := by
  have hM : (MvPolynomial.eval₂Hom σ0 (matrixVariableValues S G l)).mapMatrix
      (Matrix.of fun i j : Fin S.jetData.rank => (MvPolynomial.X (some (i, j)) :
        MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))) = G := by
    ext i j
    simp [matrixVariableValues]
  unfold TubeChartPoints.denominator
  rw [map_mul, map_mul, RingHom.map_det, hM, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  rfl

def fractionEval (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) (l : HahnRing κ)
    (hu : IsUnit (l * G.det * σ0 S.f)) : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* HahnRing κ :=
  IsLocalization.Away.lift (TubeChartPoints.denominator S) (g := MvPolynomial.eval₂Hom σ0 (matrixVariableValues S G l)) (by rw [eval_denominator]; exact hu)

theorem fractionEval_algebraMap (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) (l : HahnRing κ)
    (hu : IsUnit (l * G.det * σ0 S.f)) (p) :
    fractionEval S σ0 G l hu (algebraMap _ (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) p) = MvPolynomial.eval₂Hom σ0 (matrixVariableValues S G l) p := by
  unfold fractionEval
  exact IsLocalization.Away.lift_eq _ _ p

def coordinateVariableValues (t : HahnRing κ) (a : Fin S.L → HahnRing κ) (x : Fin S.jetData.rank → HahnRing κ) : Option (Fin S.L ⊕ Fin S.jetData.rank) → HahnRing κ :=
  fun o => match o with
  | none => t
  | some (Sum.inl l) => a l
  | some (Sum.inr j) => x j

def liftPoint (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ)
    (hk : ∀ c : k, σ0 (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (HahnRing κ) c)
    (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) (l : HahnRing κ) (hu : IsUnit (l * G.det * σ0 S.f))
    (t : HahnRing κ) (a : Fin S.L → HahnRing κ) (x : Fin S.jetData.rank → HahnRing κ) : S.ParameterRing →ₐ[k] HahnRing κ :=
  { MvPolynomial.eval₂Hom (fractionEval S σ0 G l hu) (coordinateVariableValues S t a x) with
    commutes' := fun c => by
      show MvPolynomial.eval₂Hom (fractionEval S σ0 G l hu) (coordinateVariableValues S t a x) (algebraMap k S.ParameterRing c) = _
      rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C,
        IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)),
        fractionEval_algebraMap, MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C, hk] }

variable (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (hk : ∀ c : k, σ0 (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (HahnRing κ) c)
  (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) (l : HahnRing κ) (hu : IsUnit (l * G.det * σ0 S.f))
  (t : HahnRing κ) (a : Fin S.L → HahnRing κ) (x : Fin S.jetData.rank → HahnRing κ)

private theorem liftPoint_apply' (p : S.ParameterRing) :
    liftPoint S σ0 hk G l hu t a x p = MvPolynomial.eval₂Hom (fractionEval S σ0 G l hu) (coordinateVariableValues S t a x) p :=
  rfl

theorem liftPoint_C (z) : liftPoint S σ0 hk G l hu t a x (MvPolynomial.C z) = fractionEval S σ0 G l hu z := by
  rw [liftPoint_apply', MvPolynomial.eval₂Hom_C]

theorem sectionCoordinate_liftPoint (c) : S.baseMap (liftPoint S σ0 hk G l hu t a x) c = σ0 c := by
  unfold JetSetup.baseMap
  rw [AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', IsScalarTower.coe_toAlgHom',
    MvPolynomial.algebraMap_eq, liftPoint_C,
    IsScalarTower.algebraMap_apply (powerSubalgebra k Q.baseIdeal q)
      (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)),
    fractionEval_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]

theorem matrixCoordinate_liftPoint : S.groupMatrix (liftPoint S σ0 hk G l hu t a x) = G := by
  ext i j
  unfold JetSetup.groupMatrix JetSetup.ofFraction
  rw [Matrix.of_apply, liftPoint_C, fractionEval_algebraMap, MvPolynomial.eval₂Hom_X']
  rfl

theorem scalarCoordinate_liftPoint : S.frameParameterValue (liftPoint S σ0 hk G l hu t a x) = l := by
  unfold JetSetup.frameParameterValue JetSetup.ofFraction
  rw [liftPoint_C, fractionEval_algebraMap, MvPolynomial.eval₂Hom_X']
  rfl

theorem affineCoordinate_liftPoint (i) : S.aValues (liftPoint S σ0 hk G l hu t a x) i = a i := by
  unfold JetSetup.aValues
  rw [liftPoint_apply', MvPolynomial.eval₂Hom_X']
  rfl

theorem parameter_liftPoint : S.tValue (liftPoint S σ0 hk G l hu t a x) = t := by
  unfold JetSetup.tValue
  rw [liftPoint_apply', MvPolynomial.eval₂Hom_X']
  rfl

theorem jetCoordinate_liftPoint : S.xValues (liftPoint S σ0 hk G l hu t a x) = x := by
  funext j
  unfold JetSetup.xValues
  rw [liftPoint_apply', MvPolynomial.eval₂Hom_X']
  rfl

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints
