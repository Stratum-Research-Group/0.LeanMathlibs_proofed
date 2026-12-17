import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
import Desingularization.LogResolution.UniformizationStates.ResidueLiftRingHom
open scoped NNReal

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

variable (p : ℕ) [Fact p.Prime]

abbrev PrimeField := ULift.{u} (ZMod p)

variable {K : Type u} [Field K] [CharP K p]

noncomputable def primeFieldRingHom (R : Type u) [CommRing R] [CharP R p] : PrimeField.{u} p →+* R :=
  (ZMod.castHom dvd_rfl R).comp ULift.ringEquiv.toRingHom

theorem primeField_ringHom_ext {R : Type u} [Semiring R] (f g : PrimeField.{u} p →+* R) : f = g := by
  have : f.comp ULift.ringEquiv.symm.toRingHom = g.comp ULift.ringEquiv.symm.toRingHom :=
    RingHom.ext_zmod _ _
  ext x
  have h := congrArg (fun φ => φ (ULift.ringEquiv x)) this
  simpa using h

noncomputable instance instAlgebraPrimeField (R : Type u) [CommRing R] [CharP R p] : Algebra (PrimeField.{u} p) R :=
  (primeFieldRingHom p R).toAlgebra

theorem map_algebraMap_primeField (θ : K →+* PowerSeries K) (c : PrimeField.{u} p) :
    θ (algebraMap (PrimeField.{u} p) K c) = algebraMap (PrimeField.{u} p) (PowerSeries K) c :=
  congrArg (fun φ => φ c)
    (primeField_ringHom_ext p (θ.comp (algebraMap (PrimeField.{u} p) K)) (algebraMap (PrimeField.{u} p) (PowerSeries K)))

noncomputable def primeFieldAlgHom (θ : K →+* PowerSeries K) : K →ₐ[PrimeField.{u} p] PowerSeries K :=
  { θ with commutes' := map_algebraMap_primeField p θ }

theorem algebraMap_primeField_mem (A : Subring K) (c : PrimeField.{u} p) :
    algebraMap (PrimeField.{u} p) K c ∈ A := by
  have h : algebraMap (PrimeField.{u} p) K c = (((ULift.down c).val : ℕ) : K) := by
    show (ZMod.castHom dvd_rfl K) (ULift.down c) = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (ULift.down c)]
    exact map_natCast _ _
  rw [h]
  exact natCast_mem A _

def subalgebraOfSubring (A : Subring K) : Subalgebra (PrimeField.{u} p) K :=
  { A with algebraMap_mem' := algebraMap_primeField_mem p A }

variable (v : Valuation K ℝ≥0) (θ : K →+* PowerSeries K) (ρ : ℝ≥0)

theorem familyCoeff_primeFieldAlgHom (m : ℕ) (g : K) : Desingularization.LogResolution.AlgClosedValuedFields.familyCoeff (primeFieldAlgHom p θ) m g = powerSeriesCoeff θ m g := rfl

theorem gaussNorm_primeFieldAlgHom (r : ℝ≥0) (g : K) : Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v (primeFieldAlgHom p θ) r g = gaussNorm v θ r g := rfl

theorem taylorCoeffBound_primeFieldAlgHom_subalgebraOfSubring {A : Subring K} {c : ℝ≥0} (h : IsAlmostIterativeAtRadius v θ ρ A c) :
    Desingularization.LogResolution.AlgClosedValuedFields.AlmostIterativeTaylorExpansion v (primeFieldAlgHom p θ) ρ (subalgebraOfSubring p A) c :=
  ⟨h.pos, h.lt, h.const, h.irr, h.conv, h.stab, h.unit, h.characterDegree, h.nontriv⟩

theorem isDivisionData_of_dividesUpToIndexZero {A : Subring K} {W : K} (h : DividesUpToIndexZero v θ ρ A W) :
    Desingularization.LogResolution.AlgClosedValuedFields.IsDivisionData v (primeFieldAlgHom p θ) ρ (subalgebraOfSubring p A) W :=
  h

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
