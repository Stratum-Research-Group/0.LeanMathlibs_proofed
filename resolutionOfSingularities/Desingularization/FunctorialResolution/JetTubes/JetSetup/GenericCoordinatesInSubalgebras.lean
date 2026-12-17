import Desingularization.FunctorialResolution.JetTubes.JetSetup.GenericPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameChartsInFractionField
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoordinateFieldMaps
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace SubalgebraUnits

theorem isUnit_map_right_of_mul {P F : Type*} [CommRing P] [CommRing F] (φ : P →+* F) (a b : P) (h : IsUnit (φ (a * b))) :
    IsUnit (φ b) := by
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem isUnit_of_inv_mem {k F : Type u} [Field k] [Field F] [Algebra k F] {R' : Subalgebra k F} (x : R') (hx : (x : F) ≠ 0)
    (hinv : (x : F)⁻¹ ∈ R') : IsUnit x := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  change (x : F) * (x : F)⁻¹ = 1
  exact mul_inv_cancel₀ hx

theorem codRestrict_comp_algebraMap {k : Type u} [Field k] {P E F : Type u} [CommRing P] [Algebra k P] [CommRing E] [Algebra k E]
    [CommRing F] [Algebra k F] (e : E →ₐ[k] F) (R : Subalgebra k F) (hE : ∀ x, e x ∈ R) (σ₀ : P →+* E)
    (hσ₀ : ∀ c : k, σ₀ (algebraMap k P c) = algebraMap k E c) (c : k) :
    ((e.codRestrict R hE).toRingHom.comp σ₀) (algebraMap k P c) = algebraMap k R c := by
  change (e.codRestrict R hE) (σ₀ (algebraMap k P c)) = _
  rw [hσ₀]
  exact (e.codRestrict R hE).commutes c

theorem isUnit_mul_of_inv_mem {k F : Type u} [Field k] [Field F] [Algebra k F] {R : Subalgebra k F} (x y : R) (hx : IsUnit x)
    (hy : (y : F) ≠ 0) (hinv : (y : F)⁻¹ ∈ R) : IsUnit (x * y) := by
  exact hx.mul (isUnit_of_inv_mem y hy hinv)

end SubalgebraUnits

namespace JetSetup

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.genericCoordinates_of_subalgebra {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K]
    [Algebra A K] {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
    {B : Type u} [CommRing B] [Algebra k B] {F : Type u} [Field F] [Algebra k F] {B' : Type u} [CommRing B']
    (ι : B →ₐ[k] F) (Ψ : S.AmbientFunctionField →ₐ[k] F) (σ : powerSubalgebra k Q.baseIdeal q →+* B) (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B) (l : B)
    (hu : IsUnit (l * G.det * σ S.f)) (t : B) (av : Fin S.L → B) (X : Fin S.jetData.rank → B)
    (P' : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q) →+* F)
    (hP' : IsUnit (P' ((MvPolynomial.X none : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) *
      (Matrix.of fun a b : Fin S.jetData.rank =>
        (MvPolynomial.X (some (a, b)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det *
      MvPolynomial.C S.f)))
    (h1 : ∀ c, ι (σ c) = P' (MvPolynomial.C c)) (h2 : ι l = P' (MvPolynomial.X none))
    (h3 : ∀ a b, ι (G a b) = P' (MvPolynomial.X (some (a, b))))
    (jj : B' →+* F) (t' : B') (a' : Fin S.L → B') (x' : Fin S.jetData.rank → B') (g' : Fin S.jetData.rank → Fin S.jetData.rank → B')
    (ht : ι t = jj t') (hav : ∀ l', ι (av l') = jj (a' l')) (hX : ∀ a, ι (X a) = jj (x' a))
    (hG : ∀ a b, ι (G a b) = jj (g' a b))
    (hΨc : ∀ l', Ψ (S.ambientCoordinate (Sum.inl l')) =
      IsLocalization.Away.lift _ hP' (S.coefficientMap (MvPolynomial.X l')) + jj (t' ^ S.M * a' l'))
    (hΨT : Ψ (S.ambientCoordinate (Sum.inr (Sum.inl ()))) = jj t')
    (hΨx : ∀ b, Ψ (S.ambientCoordinate (Sum.inr (Sum.inr b))) = jj (∑ a, x' a * g' a b)) :
    S.MatchesGenericCoordinates ι Ψ σ G l hu t av X := by
  refine ⟨fun l' => ?_, hΨT.trans ht.symm, fun b => ?_⟩
  · rw [hΨc l']
    simp only [map_add, map_mul, map_pow, ht, hav, S.generic_frame_lift_eq ι σ G l hu P' hP' h1 h2 h3]
  · rw [hΨx b]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, hX, hG]

end JetSetup

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
  [IsDomain (S.FrameChartAlgebra TA g Jm)]

def tubeToNormalized_algebraMap (c : k) : S.toFrameChartAlgebra TA g Jm (algebraMap k (S.TubeRing i j) c) = algebraMap k (S.FrameChartAlgebra TA g Jm) c := rfl

def tubeToNormalizedAlgHom : S.TubeRing i j →ₐ[k] S.FrameChartAlgebra TA g Jm := { S.toFrameChartAlgebra TA g Jm with commutes' := S.tubeToNormalized_algebraMap TA g Jm }

def tubeToFractionAlgHom : S.TubeRing i j →ₐ[k] S.FrameChartField TA g Jm := (S.frameChartToField TA g Jm).comp (S.tubeToNormalizedAlgHom TA g Jm)

def fractionPoly_C_eq (c : powerSubalgebra k Q.baseIdeal q) : S.frameChartPolyEval TA g Jm (MvPolynomial.C c) =
    S.tubeToFractionAlgHom TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) := MvPolynomial.eval₂Hom_C _ _ _

def fractionPoly_X_scale : S.frameChartPolyEval TA g Jm (MvPolynomial.X none) =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm (Sum.inr (Sum.inl ()))) := MvPolynomial.eval₂Hom_X' _ _ _

def fractionPoly_X_frame (a b : Fin S.jetData.rank) : S.frameChartPolyEval TA g Jm (MvPolynomial.X (some (a, b))) =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm (Sum.inl (a, b))) := MvPolynomial.eval₂Hom_X' _ _ _

def tubeToFraction_unitElement_ne_zero (hu : S.FrameDenominatorIsUnit TA g Jm) :
    S.tubeToFractionAlgHom TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f)) ≠ 0 :=
  (S.fractionPoly_C_eq TA g Jm S.f ▸ JetTubes.SubalgebraUnits.isUnit_map_right_of_mul (S.frameChartPolyEval TA g Jm) _ _ hu).ne_zero

variable (R : Subalgebra k (S.FrameChartField TA g Jm))
  (hE : ∀ e, S.tubeToFractionAlgHom TA g Jm e ∈ R) (hZ : ∀ z, algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) ∈ R)

def tubeToSubalgebra : S.TubeRing i j →ₐ[k] R := (S.tubeToFractionAlgHom TA g Jm).codRestrict R hE

def tubeToSubalgebra_val (e : S.TubeRing i j) : (S.tubeToSubalgebra TA g Jm R hE e : S.FrameChartField TA g Jm) = S.tubeToFractionAlgHom TA g Jm e := rfl

def tubeToSubalgebra_val_eq_algebraMap (e : S.TubeRing i j) : (S.tubeToSubalgebra TA g Jm R hE e : S.FrameChartField TA g Jm) =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.toFrameChartAlgebra TA g Jm e) := rfl

def constantsToSubalgebra : powerSubalgebra k Q.baseIdeal q →+* R :=
  (S.tubeToSubalgebra TA g Jm R hE).toRingHom.comp ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C)

def constantsToSubalgebra_val (c : powerSubalgebra k Q.baseIdeal q) : (S.constantsToSubalgebra TA g Jm R hE c : S.FrameChartField TA g Jm) =
    S.tubeToFractionAlgHom TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) := rfl

def constantsToSubalgebra_algebraMap (c : k) : S.constantsToSubalgebra TA g Jm R hE (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k R c :=
  JetTubes.SubalgebraUnits.codRestrict_comp_algebraMap (S.tubeToFractionAlgHom TA g Jm) R hE _ (fun _ => rfl) c

def coordInSubalgebra (z : S.FrameVariables) : R := ⟨_, hZ z⟩

def coordInSubalgebra_val (z : S.FrameVariables) : (S.coordInSubalgebra TA g Jm R hZ z : S.FrameChartField TA g Jm) =
    algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) := rfl

def frameInSubalgebra : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) R := Matrix.of fun a b => S.coordInSubalgebra TA g Jm R hZ (Sum.inl (a, b))

def parameterInSubalgebra : R := S.tubeToSubalgebra TA g Jm R hE TA.embeddingData.parameter

def shiftInSubalgebra (l : Fin S.L) : R := S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inr l))

def frameCoordInSubalgebra (l : Fin S.jetData.rank) : R :=
  S.tubeToSubalgebra TA g Jm R hE (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))

def isUnit_subalgebra_scale_det (hlg : IsUnit (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ())) * (S.frameInSubalgebra TA g Jm R hZ).det))
    (hf : (S.tubeToFractionAlgHom TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f)))⁻¹ ∈ R)
    (hu : S.FrameDenominatorIsUnit TA g Jm) :
    IsUnit (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ())) * (S.frameInSubalgebra TA g Jm R hZ).det * S.constantsToSubalgebra TA g Jm R hE S.f) :=
  JetTubes.SubalgebraUnits.isUnit_mul_of_inv_mem _ _ hlg (S.tubeToFraction_unitElement_ne_zero TA g Jm hu) hf

def coordinateMapToSubalgebra (hlg : IsUnit (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ())) * (S.frameInSubalgebra TA g Jm R hZ).det))
    (hf : (S.tubeToFractionAlgHom TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f)))⁻¹ ∈ R)
    (hu : S.FrameDenominatorIsUnit TA g Jm) : S.ParameterRing →ₐ[k] R :=
  S.genericPoint (S.constantsToSubalgebra TA g Jm R hE) (S.constantsToSubalgebra_algebraMap TA g Jm R hE) (S.frameInSubalgebra TA g Jm R hZ)
    (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ()))) (S.isUnit_subalgebra_scale_det TA g Jm R hE hZ hlg hf hu) (S.parameterInSubalgebra TA g Jm R hE)
    (S.shiftInSubalgebra TA g Jm R hZ) (S.frameCoordInSubalgebra TA g Jm R hE)

def subalgebraGenericCoordinates (hlg : IsUnit (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ())) * (S.frameInSubalgebra TA g Jm R hZ).det))
    (hf : (S.tubeToFractionAlgHom TA g Jm (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C S.f)))⁻¹ ∈ R)
    (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) :
    S.MatchesGenericCoordinates R.val (S.coordinateFieldMap TA g Jm hu hinj) (S.constantsToSubalgebra TA g Jm R hE) (S.frameInSubalgebra TA g Jm R hZ)
      (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ()))) (S.isUnit_subalgebra_scale_det TA g Jm R hE hZ hlg hf hu) (S.parameterInSubalgebra TA g Jm R hE)
      (S.shiftInSubalgebra TA g Jm R hZ) (S.frameCoordInSubalgebra TA g Jm R hE) :=
  JetTubes.JetSetup.genericCoordinates_of_subalgebra S R.val (S.coordinateFieldMap TA g Jm hu hinj) (S.constantsToSubalgebra TA g Jm R hE) (S.frameInSubalgebra TA g Jm R hZ)
    (S.coordInSubalgebra TA g Jm R hZ (Sum.inr (Sum.inl ()))) (S.isUnit_subalgebra_scale_det TA g Jm R hE hZ hlg hf hu) (S.parameterInSubalgebra TA g Jm R hE)
    (S.shiftInSubalgebra TA g Jm R hZ) (S.frameCoordInSubalgebra TA g Jm R hE) (S.frameChartPolyEval TA g Jm) hu
    (fun c => (S.fractionPoly_C_eq TA g Jm c).symm) (S.fractionPoly_X_scale TA g Jm).symm
    (fun a b => (S.fractionPoly_X_frame TA g Jm a b).symm)
    (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)) (S.tubeParameter TA g Jm) (fun l => S.frameVariable TA g Jm (Sum.inr (Sum.inr l)))
    (S.tubeCoordinate TA g Jm) (fun a b => S.frameVariable TA g Jm (Sum.inl (a, b))) rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun l' => S.coordinateFieldMap_coordinate TA g Jm hu hinj (Sum.inl l')) (S.coordinateFieldMap_coordinate TA g Jm hu hinj _)
    (fun b => S.coordinateFieldMap_coordinate TA g Jm hu hinj (Sum.inr (Sum.inr b)))

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
