import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

noncomputable abbrev normalizedChartAlgebra (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    Algebra (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) := inferInstance

attribute [local instance] normalizedChartAlgebra

end JetSetup
end
end Desingularization.FunctorialResolution.JetTubes

namespace Desingularization.FunctorialResolution.JetTubes.JetSetup
noncomputable section
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
attribute [local instance] chartAlgebra tubeRingAlgebra
attribute [local instance] normalizedChartAlgebra

section

variable (h : MvPolynomial (Fin S.L) k) {R Aa : Type u} [CommRing R] [CommRing Aa] [Algebra R Aa]
  [Algebra R (S.AwayShiftedCoord h)]

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.algebraMap_tmul (r : R) :
    algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap R Aa r) = (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h)) (algebraMap R (S.AwayShiftedCoord h) r) :=
  Algebra.TensorProduct.tmul_one_eq_one_tmul r

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.toTensor_apply (x : S.ParameterRing) : S.toTensorChart h (R := R) (Aa := Aa) x = (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h)) (algebraMap S.ParameterRing (S.AwayShiftedCoord h) x) := rfl

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.toTensor_eq : S.toTensorChart h (R := R) (Aa := Aa) = (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h)).toRingHom.comp (algebraMap S.ParameterRing (S.AwayShiftedCoord h)) := rfl

variable {κ : Type u} [Field κ] [Algebra k κ] [Algebra k Aa]

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.point_comp (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (w : (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) →+* HahnRing κ)
    (hw : (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h (R := R) (Aa := Aa))) (x : S.ParameterRing) :
    ξ x = w (S.toTensorChart h (R := R) (Aa := Aa) x) :=
  DFunLike.congr_fun hw x

def _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.tensorPoint (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (w : (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) →+* HahnRing κ)
    (hw : (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h (R := R) (Aa := Aa)))
    (Hk : ∀ c : k, algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap k Aa c) = S.toTensorChart h (R := R) (Aa := Aa) (algebraMap k S.ParameterRing c)) :
    Aa →ₐ[k] HahnRing κ :=
  { toRingHom := w.comp (algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)))
    commutes' := fun c => (congrArg w (Hk c)).trans ((TensorLift.point_comp S h ξ w hw _).symm.trans (ξ.commutes c)) }

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.tensorPoint_apply (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (w : (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) →+* HahnRing κ)
    (hw : (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h (R := R) (Aa := Aa)))
    (Hk : ∀ c : k, algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap k Aa c) = S.toTensorChart h (R := R) (Aa := Aa) (algebraMap k S.ParameterRing c))
    (a : Aa) : TensorLift.tensorPoint S h ξ w hw Hk a = w (algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) a) := rfl

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.point_isUnit (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (w : (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) →+* HahnRing κ)
    (hw : (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h (R := R) (Aa := Aa))) :
    IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := by
  rw [TensorLift.point_comp S h ξ w hw, TensorLift.toTensor_apply S h]
  exact ((IsLocalization.Away.algebraMap_isUnit (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) :
    IsUnit (algebraMap S.ParameterRing (S.AwayShiftedCoord h) (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))).map (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h))).map w

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.point_lift (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (w : (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) →+* HahnRing κ)
    (hw : (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h (R := R) (Aa := Aa)))
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (x : S.AwayShiftedCoord h) :
    IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hu x = w ((SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h)) x) := by
  have H1 : (IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hu : S.AwayShiftedCoord h →+* HahnRing κ).comp
      (algebraMap S.ParameterRing (S.AwayShiftedCoord h)) = (ξ : S.ParameterRing →+* HahnRing κ) :=
    IsLocalization.Away.lift_comp _ hu
  have H2 : (w.comp (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h)).toRingHom).comp (algebraMap S.ParameterRing (S.AwayShiftedCoord h)) = (ξ : S.ParameterRing →+* HahnRing κ) := by
    rw [RingHom.comp_assoc, ← TensorLift.toTensor_eq S h, hw]
  have H : (IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hu : S.AwayShiftedCoord h →+* HahnRing κ) =
      w.comp (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h)).toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (H1.trans H2.symm)
  exact DFunLike.congr_fun H x

lemma _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.point_parameter (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (w : (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) →+* HahnRing κ)
    (hw : (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h (R := R) (Aa := Aa))) (T : Aa)
    (HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (R := R) (Aa := Aa) (MvPolynomial.X none)) :
    w (algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T) = S.tValue ξ :=
  (congrArg w HT).trans (TensorLift.point_comp S h ξ w hw _).symm

end

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.algebraMap_scalar_eq (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (c : k) :
    algebraMap k (S.normalizedChart h 𝔞 b) c = S.toNormalizedChart h 𝔞 b
      (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (algebraMap k S.ParameterPolynomialRing c)))) := by
  have e1 : algebraMap k (S.normalizedChart h 𝔞 b) c = S.toNormalizedChart h 𝔞 b (algebraMap k (S.DilatationPolynomialRing h) c) :=
    IsScalarTower.algebraMap_apply k (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) c
  have e2 : algebraMap k (S.DilatationPolynomialRing h) c = MvPolynomial.C (algebraMap k (S.chartDilatation h) c) := MvPolynomial.algebraMap_apply c
  have e3 : algebraMap k (S.chartDilatation h) c = algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap k (S.LocalizedParameterRing h) c) :=
    IsScalarTower.algebraMap_apply k (S.LocalizedParameterRing h) (S.chartDilatation h) c
  have e4 : algebraMap k (S.LocalizedParameterRing h) c = algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (algebraMap k S.ParameterPolynomialRing c) :=
    IsScalarTower.algebraMap_apply k S.ParameterPolynomialRing (S.LocalizedParameterRing h) c
  exact e1.trans (congrArg (S.toNormalizedChart h 𝔞 b) (e2.trans (congrArg MvPolynomial.C (e3.trans (congrArg _ e4)))))

end
end Desingularization.FunctorialResolution.JetTubes.JetSetup

namespace Desingularization.FunctorialResolution.JetTubes
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct
noncomputable section
namespace JetSetup
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
attribute [local instance] chartAlgebra tubeRingAlgebra
attribute [local instance] normalizedChartAlgebra

private theorem tensor_tmul_of_chart (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (z : S.DilatationPolynomialRing h) :
    letI := φ.toAlgebra
    algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (S.toNormalizedChart h 𝔞 b z) = (SmoothCoverDescent.tensorIncludeRight (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (φ z) := by
  letI := φ.toAlgebra
  exact TensorLift.algebraMap_tmul S h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) z

end JetSetup
end
end Desingularization.FunctorialResolution.JetTubes

namespace Desingularization.FunctorialResolution.JetTubes.JetSetup
noncomputable section
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
attribute [local instance] chartAlgebra tubeRingAlgebra
attribute [local instance] normalizedChartAlgebra

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorLift.tensor_parameter_compatible' (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    letI := φ.toAlgebra
    algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (S.normalizedChartParameter h 𝔞 b) = S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (MvPolynomial.X none) := by
  letI := φ.toAlgebra
  have e1 : S.parameterSubstitution S.parameterVariable = MvPolynomial.X none := by simp [JetSetup.parameterSubstitution, JetSetup.parameterVariable]
  exact ((S.tensor_tmul_of_chart h φ 𝔞 b (S.chartParameter h)).trans (congrArg (SmoothCoverDescent.tensorIncludeRight (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) ((h1 S.parameterVariable).trans (congrArg _ e1)))).trans
    (TensorLift.toTensor_apply S h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (MvPolynomial.X none)).symm

end
end Desingularization.FunctorialResolution.JetTubes.JetSetup

namespace Desingularization.FunctorialResolution.JetTubes
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct
noncomputable section
namespace JetSetup
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)
attribute [local instance] chartAlgebra tubeRingAlgebra
attribute [local instance] normalizedChartAlgebra

def TensorScalarsCompatible : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
      (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
        algebraMap S.ParameterRing _ (S.parameterSubstitution p))
      (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j))))
      (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h),
    letI := φ.toAlgebra
    ∀ c : k, algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (algebraMap k (S.normalizedChart h 𝔞 b) c) =
      S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (algebraMap k S.ParameterRing c)

private theorem tensor_scalars_of_chart (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j))))
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    letI := φ.toAlgebra
    ∀ c : k, algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (algebraMap k (S.normalizedChart h 𝔞 b) c) =
      S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (algebraMap k S.ParameterRing c) := by
  letI := φ.toAlgebra
  intro c
  have e5 : S.parameterSubstitution (algebraMap k S.ParameterPolynomialRing c) = algebraMap k S.ParameterRing c := S.parameterSubstitution.commutes c
  have e6 := S.tensor_tmul_of_chart h φ 𝔞 b
    (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (algebraMap k S.ParameterPolynomialRing c))))
  have e7 := TensorLift.toTensor_apply S h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (algebraMap k S.ParameterRing c)
  exact (congrArg (algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h))) (TensorLift.algebraMap_scalar_eq S h 𝔞 b c)).trans
    ((e6.trans (congrArg (SmoothCoverDescent.tensorIncludeRight (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) ((h1 _).trans (congrArg _ e5)))).trans e7.symm)

theorem tensor_scalars_compatible : S.TensorScalarsCompatible := S.tensor_scalars_of_chart

def TensorConstantsCompatible : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
      (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
        algebraMap S.ParameterRing _ (S.parameterSubstitution p))
      (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j))))
      (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h),
    letI := φ.toAlgebra
    ∀ p : S.ParameterPolynomialRing, ∃ a : S.normalizedChart h 𝔞 b, algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) a = S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (S.parameterSubstitution p)

private theorem tensor_constants_of_chart (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j))))
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    letI := φ.toAlgebra
    ∀ p : S.ParameterPolynomialRing, ∃ a : S.normalizedChart h 𝔞 b, algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) a = S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (S.parameterSubstitution p) := by
  letI := φ.toAlgebra
  intro p
  exact ⟨S.toNormalizedChart h 𝔞 b (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))),
    ((S.tensor_tmul_of_chart h φ 𝔞 b _).trans (congrArg (SmoothCoverDescent.tensorIncludeRight (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (h1 p))).trans
      (TensorLift.toTensor_apply S h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (S.parameterSubstitution p)).symm⟩

theorem tensor_constants_compatible : S.TensorConstantsCompatible := S.tensor_constants_of_chart

def TensorCoordinatesCompatible : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
      (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
        algebraMap S.ParameterRing _ (S.parameterSubstitution p))
      (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j))))
      (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h),
    letI := φ.toAlgebra
    ∀ j : Fin S.jetData.rank, ∃ a : S.normalizedChart h 𝔞 b, algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) a =
      S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (MvPolynomial.X (some (Sum.inr j)))

private theorem tensor_coordinates_of_chart (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j))))
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    letI := φ.toAlgebra
    ∀ j : Fin S.jetData.rank, ∃ a : S.normalizedChart h 𝔞 b, algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) a =
      S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (MvPolynomial.X (some (Sum.inr j))) := by
  letI := φ.toAlgebra
  intro j
  exact ⟨S.toNormalizedChart h 𝔞 b (MvPolynomial.X j), ((S.tensor_tmul_of_chart h φ 𝔞 b _).trans (congrArg (SmoothCoverDescent.tensorIncludeRight (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (h2 j))).trans
    (TensorLift.toTensor_apply S h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (MvPolynomial.X (some (Sum.inr j)))).symm⟩

theorem tensor_coordinates_compatible : S.TensorCoordinatesCompatible := S.tensor_coordinates_of_chart

def TensorIdealCompatible : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
      (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
        algebraMap S.ParameterRing _ (S.parameterSubstitution p))
      (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j))))
      (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (𝔟 : Ideal (S.DilatationPolynomialRing h))
      (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
          (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
          (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
            (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
              Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤)))
      (hb : b ∈ 𝔟),
    letI := φ.toAlgebra
    ∀ (κ : Type u) [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] HahnRing κ),
      (∃ w : (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) →+* HahnRing κ, (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b))) →
      S.tValue ξ ≠ 0 → hahnNorm (S.tValue ξ) < 1 →
      S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
        (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
        (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))

private theorem tensor_ideal_of_chart (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j))))
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (𝔟 : Ideal (S.DilatationPolynomialRing h))
    (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤)))
    (hb : b ∈ 𝔟) :
    letI := φ.toAlgebra
    ∀ (κ : Type u) [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] HahnRing κ),
      (∃ w : (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) →+* HahnRing κ, (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b))) →
      S.tValue ξ ≠ 0 → hahnNorm (S.tValue ξ) < 1 →
      S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
        (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
        (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)) := by
  letI := φ.toAlgebra
  intro κ _ _ ξ hw0 ht0 ht1
  refine hw0.elim fun w hw => ?_
  have Hk := S.tensor_scalars_of_chart h φ h1 h2 𝔞 b
  have hT : TensorLift.tensorPoint S h ξ w hw Hk (S.normalizedChartParameter h 𝔞 b) = S.tValue ξ :=
    (TensorLift.tensorPoint_apply S h ξ w hw Hk _).trans (TensorLift.point_parameter S h ξ w hw _ (TensorLift.tensor_parameter_compatible' S h φ h1 𝔞 b))
  have hT0 : TensorLift.tensorPoint S h ξ w hw Hk (S.normalizedChartParameter h 𝔞 b) ≠ 0 := hT.symm ▸ ht0
  have hT1 : hahnNorm (TensorLift.tensorPoint S h ξ w hw Hk (S.normalizedChartParameter h 𝔞 b)) < 1 := hT.symm ▸ ht1
  let y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b) := ⟨TensorLift.tensorPoint S h ξ w hw Hk, hT0, hT1⟩
  have hu := TensorLift.point_isUnit S h ξ w hw
  have hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z := fun z =>
    (TensorLift.tensorPoint_apply S h ξ w hw Hk _).trans
      ((congrArg w (S.tensor_tmul_of_chart h φ 𝔞 b z)).trans (TensorLift.point_lift S h ξ w hw hu (φ z)).symm)
  exact S.fiberConditionAtPoint h φ h1 𝔞 𝔟 h3 b hb y ξ hu hc

theorem tensor_ideal_compatible : S.TensorIdealCompatible := S.tensor_ideal_of_chart

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
