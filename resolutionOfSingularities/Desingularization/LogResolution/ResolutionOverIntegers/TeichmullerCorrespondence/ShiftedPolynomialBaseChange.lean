import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
open scoped TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe w

noncomputable section

abbrev IntPolynomial (n : ℕ) := MvPolynomial (Fin n) ℤ
abbrev IteratedPolynomial (n : ℕ) := MvPolynomial (Fin n) (IntPolynomial n)

variable {n : ℕ} {S : Type w} [CommRing S]

def ChartRing (_C : LogChart n S) : Type w := S
instance instCommRingChartRing (C : LogChart n S) : CommRing (ChartRing C) := inferInstanceAs (CommRing S)
instance instAlgebraIntPolynomialChartRing (C : LogChart n S) : Algebra (IntPolynomial n) (ChartRing C) := (C.τ : IntPolynomial n →+* S).toAlgebra
instance instFormallyEtaleIntPolynomialChartRing (C : LogChart n S) : Algebra.FormallyEtale (IntPolynomial n) (ChartRing C) := C.etale
instance instEssFiniteTypeIntPolynomialChartRing (C : LogChart n S) : Algebra.EssFiniteType (IntPolynomial n) (ChartRing C) := C.eft

theorem coe_algebraMap_chartRing (C : LogChart n S) (r : IntPolynomial n) : (algebraMap (IntPolynomial n) (ChartRing C) r : S) = C.τ r := rfl

noncomputable def coordMonomial (C : LogChart n S) (γ : Fin n → ℕ) : S := ∏ i, C.coord i ^ γ i

abbrev PolynomialBaseChange (C : LogChart n S) := IteratedPolynomial n ⊗[IntPolynomial n] ChartRing C

noncomputable def includeRight (C : LogChart n S) : S →+* PolynomialBaseChange C :=
  (Algebra.TensorProduct.includeRight : ChartRing C →ₐ[IntPolynomial n] PolynomialBaseChange C).toRingHom

noncomputable def tensorX (C : LogChart n S) (i : Fin n) : PolynomialBaseChange C := (MvPolynomial.X i : IteratedPolynomial n) ⊗ₜ (1 : ChartRing C)

noncomputable def shiftHom (C : LogChart n S) (γ : Fin n → ℕ) : IntPolynomial n →+* PolynomialBaseChange C :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => includeRight C (C.coord i) + tensorX C i * includeRight C (C.logCoordOrOne i * coordMonomial C γ)

def ShiftedPolynomialBaseChange (C : LogChart n S) (_γ : Fin n → ℕ) : Type w := PolynomialBaseChange C
instance instCommRingShiftedPolynomialBaseChange (C : LogChart n S) (γ : Fin n → ℕ) : CommRing (ShiftedPolynomialBaseChange C γ) :=
  inferInstanceAs (CommRing (PolynomialBaseChange C))
instance instAlgebraIteratedPolynomialShiftedPolynomialBaseChange (C : LogChart n S) (γ : Fin n → ℕ) : Algebra (IteratedPolynomial n) (ShiftedPolynomialBaseChange C γ) :=
  inferInstanceAs (Algebra (IteratedPolynomial n) (PolynomialBaseChange C))
instance instFormallyEtaleIteratedPolynomialShiftedPolynomialBaseChange (C : LogChart n S) (γ : Fin n → ℕ) :
    Algebra.FormallyEtale (IteratedPolynomial n) (ShiftedPolynomialBaseChange C γ) :=
  inferInstanceAs (Algebra.FormallyEtale (IteratedPolynomial n) (PolynomialBaseChange C))
instance instEssFiniteTypeIteratedPolynomialShiftedPolynomialBaseChange (C : LogChart n S) (γ : Fin n → ℕ) :
    Algebra.EssFiniteType (IteratedPolynomial n) (ShiftedPolynomialBaseChange C γ) :=
  inferInstanceAs (Algebra.EssFiniteType (IteratedPolynomial n) (PolynomialBaseChange C))
instance instAlgebraIntPolynomialShiftedPolynomialBaseChange (C : LogChart n S) (γ : Fin n → ℕ) : Algebra (IntPolynomial n) (ShiftedPolynomialBaseChange C γ) :=
  (shiftHom C γ).toAlgebra

def toShifted (C : LogChart n S) (γ : Fin n → ℕ) : PolynomialBaseChange C →+* ShiftedPolynomialBaseChange C γ := RingHom.id _

theorem algebraMap_intPolynomial_eq_toShifted (C : LogChart n S) (γ : Fin n → ℕ) (r : IntPolynomial n) :
    algebraMap (IntPolynomial n) (ShiftedPolynomialBaseChange C γ) r = toShifted C γ (shiftHom C γ r) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm
