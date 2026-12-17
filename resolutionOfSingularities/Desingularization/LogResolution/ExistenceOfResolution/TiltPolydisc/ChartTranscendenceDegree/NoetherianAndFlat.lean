import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Smooth.Flat
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.NoetherianAndFlat
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isNoetherianRing_of_isLocalization_int (Λ : Type*) [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] : IsNoetherianRing Λ :=
  IsLocalization.isNoetherianRing M Λ inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isNoetherianRing_of_finiteType {Λ : Type*} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {T : Type*} [CommRing T]
    [Algebra Λ T] (hft : (algebraMap Λ T).FiniteType) : IsNoetherianRing T := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isNoetherianRing_of_isLocalization_int Λ M
  haveI : Algebra.FiniteType Λ T := RingHom.finiteType_algebraMap.mp hft
  exact Algebra.FiniteType.isNoetherianRing Λ T

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.flat_coordinates {Λ : Type*} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {n : ℕ} {T : Type*}
    [CommRing T] [Algebra Λ T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (hft : (algebraMap Λ T).FiniteType) :
    @Module.Flat (MvPolynomial (Fin n) ℤ) T _ _ (C.τ.toAlgebra.toModule) := by
  letI : Algebra (MvPolynomial (Fin n) ℤ) T := C.τ.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ) := MvPolynomial.algebraMvPolynomial
  letI : Algebra (MvPolynomial (Fin n) Λ) T :=
    (MvPolynomial.aeval (R := Λ) (fun i => C.coord i)).toRingHom.toAlgebra
  haveI hΛ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isNoetherianRing_of_isLocalization_int Λ M
  haveI : IsScalarTower Λ (MvPolynomial (Fin n) Λ) T := IsScalarTower.of_algebraMap_eq (fun x => by
    change algebraMap Λ T x = (MvPolynomial.aeval (R := Λ) (fun i => C.coord i)) (MvPolynomial.C x)
    simp [MvPolynomial.aeval_C])
  haveI : IsScalarTower (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ) T := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    apply MvPolynomial.ringHom_ext
    · intro a
      have h := RingHom.ext_int ((algebraMap (MvPolynomial (Fin n) Λ) T).comp
        ((algebraMap (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ)).comp MvPolynomial.C))
        ((algebraMap (MvPolynomial (Fin n) ℤ) T).comp MvPolynomial.C)
      exact (RingHom.congr_fun h a).symm
    · intro i
      change C.τ (MvPolynomial.X i) = (MvPolynomial.aeval (R := Λ) (fun i => C.coord i))
        (MvPolynomial.map (algebraMap ℤ Λ) (MvPolynomial.X i))
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) T := C.etale
  haveI : IsLocalization (M.map (MvPolynomial.C (σ := Fin n))) (MvPolynomial (Fin n) Λ) :=
    MvPolynomial.isLocalization M Λ
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ) :=
    Algebra.FormallyEtale.of_isLocalization (M.map (MvPolynomial.C (σ := Fin n)))
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) Λ) T :=
    Algebra.FormallyEtale.of_restrictScalars (R := MvPolynomial (Fin n) ℤ)
  haveI : Algebra.FiniteType Λ T := RingHom.finiteType_algebraMap.mp hft
  haveI : Algebra.FiniteType (MvPolynomial (Fin n) Λ) T :=
    Algebra.FiniteType.of_restrictScalars_finiteType Λ _ T
  haveI : Algebra.FinitePresentation (MvPolynomial (Fin n) Λ) T :=
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  haveI : Algebra.Smooth (MvPolynomial (Fin n) Λ) T := ⟨inferInstance, inferInstance⟩
  haveI : Module.Flat (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ) :=
    IsLocalization.flat _ (M.map (MvPolynomial.C (σ := Fin n)))
  exact Module.Flat.trans (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ) T

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.NoetherianAndFlat
