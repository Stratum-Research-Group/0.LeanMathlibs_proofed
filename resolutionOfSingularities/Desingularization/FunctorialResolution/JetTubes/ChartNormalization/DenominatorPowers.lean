import Desingularization.FunctorialResolution.JetTubes.ChartNormalization.Denominators
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchParameters.PatchParameters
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

variable {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b ≠ 0)

theorem toFunctionField_C_localization (r : S.LocalizedParameterRing h) : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) r)) = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hh r := by
  simp only [_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField, MvPolynomial.eval₂Hom_C, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.subringToField, RingHom.comp_apply]
  change _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.parameterAwayToField hh (algebraMap (S.LocalizedParameterRing h) _ r) = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hh r
  rw [_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.parameterAwayToField, IsLocalization.Away.lift_eq]

theorem toLocalization_invSelf : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hh (IsLocalization.Away.invSelf (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) = (S.baseEmbedding h)⁻¹ := by
  have e := congrArg (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hh)
    (IsLocalization.Away.mul_invSelf (S := S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing))
  rw [map_mul (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hh), map_one (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField hh), _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField_algebraMap, S.polynomialEmbed_rename] at e
  exact eq_inv_of_mul_eq_one_right e

theorem algebraMap_denominatorPolynomial : algebraMap (AmbientPolynomials S) S.AmbientFunctionField (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h)) = S.baseEmbedding h * S.tCoordinate := by
  rw [← polynomialEmbedding_eq, map_mul S.polynomialEmbed, S.polynomialEmbed_rename, S.polynomialEmbed_parameter]

theorem toFunctionField_mem_range (z : S.DilatationPolynomialRing h) : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh z ∈ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).range := ⟨algebraMap _ _ z, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField_algebraMap hh b hb z⟩

theorem algebraMap_mem_range (z : AmbientPolynomials S) : algebraMap (AmbientPolynomials S) S.AmbientFunctionField z ∈ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).range := by
  rw [← toFunctionField_chartEval hh]
  exact toFunctionField_mem_range hh b hb _

theorem toFunctionField_C_invSelf : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
    (IsLocalization.Away.invSelf (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)))) = (S.baseEmbedding h)⁻¹ := by
  rw [toFunctionField_C_localization, toLocalization_invSelf]

theorem localizedMap_inv_val : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) *
    IsLocalization.Away.invSelf (b * S.chartParameter h)) = (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b)⁻¹ := by
  rw [map_mul (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb), _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField_algebraMap, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField_invSelf, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField_parameter, mul_inv, mul_comm (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ S.parameter_ne_zero, one_mul]

theorem localizedMap_parameter_inv : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) b * IsLocalization.Away.invSelf (b * S.chartParameter h)) =
    S.tCoordinate⁻¹ := by
  rw [map_mul (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb), _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField_algebraMap, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField_invSelf, mul_inv, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

theorem inv_mul_mem {R : Subring S.AmbientFunctionField} {x y : S.AmbientFunctionField} (hx : x⁻¹ ∈ R) (hy : y⁻¹ ∈ R) : (x * y)⁻¹ ∈ R := by
  rw [mul_inv]
  exact mul_mem hx hy

theorem inv_pow_mem {R : Subring S.AmbientFunctionField} {x : S.AmbientFunctionField} (hx : x⁻¹ ∈ R) (n : ℕ) : (x ^ n)⁻¹ ∈ R := by
  rw [← inv_pow]
  exact pow_mem hx n

theorem exists_pow_mul_eq_polynomial : ∃ (n : ℕ) (Qb : AmbientPolynomials S), algebraMap (AmbientPolynomials S) S.AmbientFunctionField Qb = (S.baseEmbedding h * S.tCoordinate) ^ n * _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b := by
  obtain ⟨n, Z, hZ⟩ := exists_denominator_chart S h b
  refine ⟨n, Z, ?_⟩
  rw [← toFunctionField_chartEval hh, ← hZ, map_mul (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh), map_pow (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh), toFunctionField_chartEval hh, algebraMap_denominatorPolynomial]

def HasDenominatorPower (s : AmbientPolynomials S) (x : S.AmbientFunctionField) : Prop :=
  ∃ (N : ℕ) (Z : AmbientPolynomials S), algebraMap (AmbientPolynomials S) S.AmbientFunctionField s ^ N * x = algebraMap (AmbientPolynomials S) S.AmbientFunctionField Z

theorem hasDenominatorPower_congr {s : AmbientPolynomials S} {x y : S.AmbientFunctionField} (e : x = y) (hy : HasDenominatorPower s y) : HasDenominatorPower s x := by
  subst e
  exact hy

theorem hasDenominatorPower_mul {s : AmbientPolynomials S} {x y : S.AmbientFunctionField} (hx : HasDenominatorPower s x) (hy : HasDenominatorPower s y) : HasDenominatorPower s (x * y) := by
  obtain ⟨N₁, Z₁, h₁⟩ := hx
  obtain ⟨N₂, Z₂, h₂⟩ := hy
  refine ⟨N₁ + N₂, Z₁ * Z₂, ?_⟩
  rw [map_mul (algebraMap (AmbientPolynomials S) S.AmbientFunctionField), ← h₁, ← h₂]
  ring

theorem hasDenominatorPower_pow {s : AmbientPolynomials S} {x : S.AmbientFunctionField} (hx : HasDenominatorPower s x) (n : ℕ) : HasDenominatorPower s (x ^ n) := by
  induction n with
  | zero => exact ⟨0, 1, by rw [pow_zero, pow_zero, one_mul, map_one]⟩
  | succ n ih =>
    rw [pow_succ]
    exact hasDenominatorPower_mul ih hx

variable {n : ℕ} {Qb : AmbientPolynomials S} (hQ : algebraMap (AmbientPolynomials S) S.AmbientFunctionField Qb = (S.baseEmbedding h * S.tCoordinate) ^ n * _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b)
include hQ

theorem hasDenominatorPower_toFunctionField (z : S.DilatationPolynomialRing h) : HasDenominatorPower (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb) (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh z) := by
  obtain ⟨N, Z, hZ⟩ := exists_denominator_chart S h z
  have hZ' := congrArg (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh) hZ
  rw [map_mul (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh), map_pow (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh), toFunctionField_chartEval hh, toFunctionField_chartEval hh] at hZ'
  refine ⟨N, Qb ^ N * Z, ?_⟩
  rw [map_mul (algebraMap (AmbientPolynomials S) S.AmbientFunctionField), map_mul (algebraMap (AmbientPolynomials S) S.AmbientFunctionField), map_pow (algebraMap (AmbientPolynomials S) S.AmbientFunctionField), ← hZ']
  ring

include hb in
theorem hasDenominatorPower_inv_mul_parameter : HasDenominatorPower (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb) ((_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b * S.tCoordinate)⁻¹) := by
  refine ⟨1, MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) ^ n * MvPolynomial.rename (baseVariableEmbedding S) (MvPolynomial.rename Sum.inl h), ?_⟩
  have hT0 := S.parameter_ne_zero
  rw [pow_one, map_mul (algebraMap (AmbientPolynomials S) S.AmbientFunctionField), map_mul (algebraMap (AmbientPolynomials S) S.AmbientFunctionField),
    map_pow (algebraMap (AmbientPolynomials S) S.AmbientFunctionField), hQ, algebraMap_denominatorPolynomial, ← polynomialEmbedding_eq, S.polynomialEmbed_rename]
  field_simp

theorem hasDenominatorPower_localizedMap (w : S.ParameterAwayLocalization h b) : HasDenominatorPower (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb) (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb w) := by
  obtain ⟨⟨z, ⟨_, m, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (b * S.chartParameter h)) w
  have hp' : w * algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) ((b * S.chartParameter h) ^ m) = algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) z := hp
  have e1 : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb w * (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b * S.tCoordinate) ^ m = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh z := by
    rw [← _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField_algebraMap hh b hb z, ← hp', map_mul (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb), _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField_algebraMap, map_pow (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh), map_mul (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh),
      _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField_parameter]
  have e2 : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb w = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh z * ((_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b * S.tCoordinate) ^ m)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (mul_ne_zero hb S.parameter_ne_zero))).2 e1
  have e3 : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh z * ((_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b * S.tCoordinate) ^ m)⁻¹ = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh z * ((_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b * S.tCoordinate)⁻¹) ^ m := by
    rw [inv_pow]
  exact hasDenominatorPower_congr (e2.trans e3) (hasDenominatorPower_mul (hasDenominatorPower_toFunctionField hh b hQ z) (hasDenominatorPower_pow (hasDenominatorPower_inv_mul_parameter hh b hb hQ) m))

omit hQ in
theorem inv_denominator_mem_range (hQ : algebraMap (AmbientPolynomials S) S.AmbientFunctionField Qb = (S.baseEmbedding h * S.tCoordinate) ^ n * _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b) :
    (algebraMap (AmbientPolynomials S) S.AmbientFunctionField (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) * Qb))⁻¹ ∈ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).range := by
  have hc : (S.baseEmbedding h)⁻¹ ∈ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).range := by
    rw [← toFunctionField_C_invSelf hh]
    exact toFunctionField_mem_range hh b hb _
  have hT' : S.tCoordinate⁻¹ ∈ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).range := ⟨_, localizedMap_parameter_inv hh b hb⟩
  have hB : (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b)⁻¹ ∈ (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).range := ⟨_, localizedMap_inv_val hh b hb⟩
  rw [map_mul (algebraMap (AmbientPolynomials S) S.AmbientFunctionField), algebraMap_denominatorPolynomial, hQ]
  exact inv_mul_mem (inv_mul_mem hc hT') (inv_mul_mem (inv_pow_mem (inv_mul_mem hc hT') n) hB)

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
