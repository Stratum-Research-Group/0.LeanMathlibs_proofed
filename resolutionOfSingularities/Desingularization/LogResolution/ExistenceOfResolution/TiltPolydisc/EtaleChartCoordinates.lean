import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.MvPolynomial.Localization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleChartCoordinates
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordinates_formallyEtale_finiteType : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartCoordinatesEtale.{u} := by
  intro Λ _ M _ n S _ _ C hft
  let _ : Algebra (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ) := MvPolynomial.algebraMvPolynomial
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) Λ) S := (MvPolynomial.aeval (R := Λ) C.coord).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ) S := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int
        ((algebraMap (MvPolynomial (Fin n) ℤ) S).comp MvPolynomial.C)
        (((algebraMap (MvPolynomial (Fin n) Λ) S).comp
          (algebraMap (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ))).comp MvPolynomial.C)) a
    · show C.τ (MvPolynomial.X i) = MvPolynomial.aeval C.coord (MvPolynomial.map (algebraMap ℤ Λ) (MvPolynomial.X i))
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
  have : Algebra.FormallyUnramified (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) Λ) :=
    Algebra.FormallyUnramified.of_isLocalization (M.map (MvPolynomial.C (σ := Fin n)))
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  refine ⟨Algebra.FormallyEtale.of_restrictScalars (R := MvPolynomial (Fin n) ℤ), ?_⟩
  have : Algebra.FiniteType Λ S := by rwa [RingHom.finiteType_algebraMap] at hft
  have : IsScalarTower Λ (MvPolynomial (Fin n) Λ) S := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    ext a
    simp [RingHom.algebraMap_toAlgebra]
  exact Algebra.FiniteType.of_restrictScalars_finiteType Λ (MvPolynomial (Fin n) Λ) S

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleChartCoordinates
