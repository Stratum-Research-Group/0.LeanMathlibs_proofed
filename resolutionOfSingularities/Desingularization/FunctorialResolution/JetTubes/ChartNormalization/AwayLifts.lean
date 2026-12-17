import Desingularization.FunctorialResolution.JetTubes.ChartNormalization.DenominatorPowers
import Desingularization.Statements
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

end JetSetup
end
end Desingularization.FunctorialResolution.JetTubes

namespace Desingularization.FunctorialResolution.JetTubes.ChartNormalization
open Desingularization.FunctorialResolution.JetTubes.JetSetup
noncomputable section
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

def awayLift (s : AmbientPolynomials S) (hs : algebraMap (AmbientPolynomials S) S.AmbientFunctionField s ≠ 0) : Localization.Away s →+* S.AmbientFunctionField :=
  IsLocalization.Away.lift s (g := algebraMap (AmbientPolynomials S) S.AmbientFunctionField) (isUnit_iff_ne_zero.2 hs)

theorem awayLift_algebraMap {s : AmbientPolynomials S} (hs : algebraMap (AmbientPolynomials S) S.AmbientFunctionField s ≠ 0) (z : AmbientPolynomials S) :
    awayLift s hs (algebraMap (AmbientPolynomials S) (Localization.Away s) z) = algebraMap (AmbientPolynomials S) S.AmbientFunctionField z := by
  unfold awayLift IsLocalization.Away.lift
  exact IsLocalization.lift_eq _ _

theorem awayLift_invSelf {s : AmbientPolynomials S} (hs : algebraMap (AmbientPolynomials S) S.AmbientFunctionField s ≠ 0) :
    awayLift s hs (IsLocalization.Away.invSelf s) = (algebraMap (AmbientPolynomials S) S.AmbientFunctionField s)⁻¹ := by
  have h1 := congrArg (awayLift s hs) (IsLocalization.Away.mul_invSelf (S := Localization.Away s) s)
  rw [map_mul, map_one, awayLift_algebraMap] at h1
  exact eq_inv_of_mul_eq_one_right h1

theorem exists_awayLift_eq_of_hasDenominatorPower {s : AmbientPolynomials S} (hs : algebraMap (AmbientPolynomials S) S.AmbientFunctionField s ≠ 0) {x : S.AmbientFunctionField} (hx : HasDenominatorPower s x) :
    ∃ y, awayLift s hs y = x := by
  obtain ⟨N, Z, hZ⟩ := hx
  refine ⟨algebraMap _ (Localization.Away s) Z * IsLocalization.Away.invSelf s ^ N, ?_⟩
  rw [map_mul, map_pow, awayLift_algebraMap, awayLift_invSelf, ← hZ, inv_pow, mul_comm (_ ^ N) x,
    mul_inv_cancel_right₀ (pow_ne_zero _ hs)]

variable {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b ≠ 0)

theorem awayLift_mem_range {n : ℕ} {Qb : AmbientPolynomials S} (hQ : algebraMap (AmbientPolynomials S) S.AmbientFunctionField Qb = (S.baseEmbedding h * S.tCoordinate) ^ n * _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b)
    (hs : algebraMap (AmbientPolynomials S) S.AmbientFunctionField (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb) ≠ 0)
    (y : Localization.Away (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb)) :
    awayLift _ hs y ∈ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).range := by
  obtain ⟨N, a, ha⟩ := IsLocalization.Away.surj (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb) y
  have hy := congrArg (awayLift _ hs) ha
  rw [map_mul, map_pow, awayLift_algebraMap, awayLift_algebraMap] at hy
  have hy' : awayLift _ hs y = algebraMap (AmbientPolynomials S) S.AmbientFunctionField a *
      ((algebraMap (AmbientPolynomials S) S.AmbientFunctionField (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb))⁻¹) ^ N := by
    rw [← hy, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hs)]
  rw [hy']
  exact mul_mem (algebraMap_mem_range hh b hb a) (pow_mem (inv_denominator_mem_range hh b hb hQ) N)

theorem mem_range_of_isIntegral {R : Type*} [CommRing R] [Algebra R S.AmbientFunctionField]
    (hR : ∀ r : R, algebraMap R S.AmbientFunctionField r ∈ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).range) {x : S.AmbientFunctionField} (hx : IsIntegral R x) :
    x ∈ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).range := by
  obtain ⟨n, Qb, hQ⟩ := exists_pow_mul_eq_polynomial hh b
  have ht : S.tCoordinate ≠ 0 := S.parameter_ne_zero
  have hs : algebraMap (AmbientPolynomials S) S.AmbientFunctionField (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb) ≠ 0 := by
    rw [map_mul, algebraMap_denominatorPolynomial, hQ]
    exact mul_ne_zero (mul_ne_zero hh ht) (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hh ht)) hb)
  set s := MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb with hs_def
  have hs0 : s ≠ 0 := fun h0 => hs (by rw [h0, map_zero])
  let _ : Algebra (Localization.Away s) S.AmbientFunctionField := (awayLift s hs).toAlgebra
  have : IsScalarTower (AmbientPolynomials S) (Localization.Away s) S.AmbientFunctionField :=
    IsScalarTower.of_algebraMap_eq (fun z => (awayLift_algebraMap hs z).symm)
  have hle : Submonoid.powers s ≤ nonZeroDivisors (AmbientPolynomials S) := powers_le_nonZeroDivisors_of_noZeroDivisors hs0
  have : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization hle
  have : IsFractionRing (Localization.Away s) S.AmbientFunctionField :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers s) (Localization.Away s) S.AmbientFunctionField
  have : IsIntegrallyClosed (Localization.Away s) := isIntegrallyClosed_of_isLocalization _ (Submonoid.powers s) hle
  have inj := IsFractionRing.injective (Localization.Away s) S.AmbientFunctionField
  have hR' : ∀ r : R, ∃ y : Localization.Away s, algebraMap (Localization.Away s) S.AmbientFunctionField y = algebraMap R S.AmbientFunctionField r := by
    intro r
    obtain ⟨w, hw⟩ := hR r
    obtain ⟨y, hy⟩ := exists_awayLift_eq_of_hasDenominatorPower hs (hasDenominatorPower_localizedMap hh b hb hQ w)
    exact ⟨y, hy.trans hw⟩
  choose ψ hψ using hR'
  let Ψ : R →+* Localization.Away s :=
    { toFun := ψ
      map_one' := inj (by rw [hψ, map_one, map_one])
      map_mul' := fun a c => inj (by rw [map_mul, hψ, hψ, hψ, map_mul])
      map_zero' := inj (by rw [hψ, map_zero, map_zero])
      map_add' := fun a c => inj (by rw [map_add, hψ, hψ, hψ, map_add]) }
  have hcomp : (algebraMap (Localization.Away s) S.AmbientFunctionField).comp Ψ = algebraMap R S.AmbientFunctionField := RingHom.ext hψ
  have hxL : IsIntegral (Localization.Away s) x := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨p.map Ψ, hp.map Ψ, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact hpx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxL
  exact awayLift_mem_range hh b hb hQ hs y

end
end Desingularization.FunctorialResolution.JetTubes.ChartNormalization

namespace Desingularization.FunctorialResolution.JetTubes
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
noncomputable section
namespace JetSetup
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
