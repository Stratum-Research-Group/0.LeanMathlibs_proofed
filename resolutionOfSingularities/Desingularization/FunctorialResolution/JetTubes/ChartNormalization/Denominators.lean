import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartImagesInFunctionField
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

namespace ChartNormalization

theorem isIntegral_trans_of_isIntegral {K R R' : Type*} [CommRing K] [CommRing R] [CommRing R'] [Algebra R K] [Algebra R' K]
    (hD : ∀ d : R', IsIntegral R (algebraMap R' K d)) {x : K} (hx : IsIntegral R' x) : IsIntegral R x := by
  let φ : R' →+* integralClosure R K :=
    (algebraMap R' K).codRestrict (integralClosure R K) (fun d => (mem_integralClosure_iff _ _).2 (hD d))
  have h1 : IsIntegral (integralClosure R K) (RingHom.id K x) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) hx
  exact isIntegral_trans x h1

theorem mul_pow_add_mul {R : Type*} [CommRing R] (A B x r P : R) (m n : ℕ) (hr : x * B ^ m = r) (hp : r * A ^ n = P) :
    (A * B) ^ (n + m) * x = A ^ m * B ^ n * P := by
  linear_combination (A ^ (n + m) * B ^ n) * hr + (A ^ m * B ^ n) * hp

theorem pow_add_mul_add {R : Type*} [CommRing R] (e p q P Q : R) (a b : ℕ) (hp : e ^ a * p = P) (hq : e ^ b * q = Q) :
    e ^ (a + b) * (p + q) = P * e ^ b + Q * e ^ a := by
  linear_combination (e ^ b) * hp + (e ^ a) * hq

end ChartNormalization

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

end JetSetup
end
end Desingularization.FunctorialResolution.JetTubes

namespace Desingularization.FunctorialResolution.JetTubes.ChartNormalization
open Desingularization.FunctorialResolution.JetTubes.JetSetup
noncomputable section
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

abbrev AmbientPolynomials : Type u := MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k

abbrev baseVariableEmbedding : Fin S.L ⊕ Unit → Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank := Sum.elim Sum.inl (fun _ => Sum.inr (Sum.inl ()))

def baseToChart (h : MvPolynomial (Fin S.L) k) : S.ParameterPolynomialRing →+* S.chartDilatation h :=
  (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)).comp (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h))

def chartEval (h : MvPolynomial (Fin S.L) k) : AmbientPolynomials S →+* S.DilatationPolynomialRing h :=
  MvPolynomial.eval₂Hom (((MvPolynomial.C : S.chartDilatation h →+* S.DilatationPolynomialRing h)).comp ((baseToChart S h).comp MvPolynomial.C))
    (Sum.elim (fun l => MvPolynomial.C (baseToChart S h (MvPolynomial.X (Sum.inl l))))
      (Sum.elim (fun _ => S.chartParameter h) (fun j => MvPolynomial.X j)))

abbrev denominatorPolynomial (h : MvPolynomial (Fin S.L) k) : S.ParameterPolynomialRing := MvPolynomial.rename Sum.inl h * S.parameterVariable

theorem chartEval_X (h : MvPolynomial (Fin S.L) k) (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) :
    chartEval S h (MvPolynomial.X v) = Sum.elim (fun l => MvPolynomial.C (baseToChart S h (MvPolynomial.X (Sum.inl l))))
      (Sum.elim (fun _ => S.chartParameter h) (fun j => MvPolynomial.X j)) v :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem chartEval_rename (h : MvPolynomial (Fin S.L) k) (p : S.ParameterPolynomialRing) :
    chartEval S h (MvPolynomial.rename (baseVariableEmbedding S) p) = MvPolynomial.C (baseToChart S h p) := by
  have e : (chartEval S h).comp (MvPolynomial.rename (baseVariableEmbedding S)).toRingHom =
      (MvPolynomial.C : S.chartDilatation h →+* S.DilatationPolynomialRing h).comp (baseToChart S h) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show chartEval S h (MvPolynomial.rename (baseVariableEmbedding S) (MvPolynomial.C c)) = MvPolynomial.C (baseToChart S h (MvPolynomial.C c))
      rw [MvPolynomial.rename_C]
      exact MvPolynomial.eval₂Hom_C _ _ _
    · intro i
      show chartEval S h (MvPolynomial.rename (baseVariableEmbedding S) (MvPolynomial.X i)) = MvPolynomial.C (baseToChart S h (MvPolynomial.X i))
      rw [MvPolynomial.rename_X, chartEval_X]
      rcases i with l | u
      · rfl
      · rfl
  exact RingHom.congr_fun e p

theorem exists_denominator_localization (h : MvPolynomial (Fin S.L) k) (x : Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) :
    ∃ (N : ℕ) (Z : S.ParameterPolynomialRing), algebraMap (S.LocalizedParameterRing h) _ (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (denominatorPolynomial S h)) ^ N * x =
      algebraMap (S.LocalizedParameterRing h) _ (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) Z) := by
  obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) x
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)) r
  refine ⟨n + m, MvPolynomial.rename Sum.inl h ^ m * S.parameterVariable ^ n * p, ?_⟩
  have hr' : x * (algebraMap (S.LocalizedParameterRing h) (Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) ^ m = algebraMap (S.LocalizedParameterRing h) _ r := by
    rw [← map_pow]; exact hr
  have hp0 : r * (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h)) ^ n = algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p := by
    rw [← map_pow]; exact hp
  have hp' := congrArg (algebraMap (S.LocalizedParameterRing h) (Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))) hp0
  rw [map_mul, map_pow] at hp'
  simp only [denominatorPolynomial, map_mul, map_pow]
  exact ChartNormalization.mul_pow_add_mul _ _ _ _ _ m n hr' hp'

theorem exists_denominator_base (h : MvPolynomial (Fin S.L) k) (β : S.chartDilatation h) :
    ∃ (N : ℕ) (Z : S.ParameterPolynomialRing), baseToChart S h (denominatorPolynomial S h) ^ N * β = baseToChart S h Z := by
  obtain ⟨N, Z, hZ⟩ := exists_denominator_localization S h β.1
  exact ⟨N, Z, Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow]; exact hZ)⟩

theorem chartEval_X_inr_inr (h : MvPolynomial (Fin S.L) k) (j : Fin S.jetData.rank) :
    chartEval S h (MvPolynomial.X (Sum.inr (Sum.inr j))) = MvPolynomial.X j :=
  chartEval_X S h _

theorem exists_denominator_chart (h : MvPolynomial (Fin S.L) k) (z : S.DilatationPolynomialRing h) :
    ∃ (N : ℕ) (Z : AmbientPolynomials S), chartEval S h (MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h)) ^ N * z = chartEval S h Z := by
  induction z using MvPolynomial.induction_on with
  | C β =>
    obtain ⟨N, Z, hZ⟩ := exists_denominator_base S h β
    exact ⟨N, MvPolynomial.rename (baseVariableEmbedding S) Z, by rw [chartEval_rename, chartEval_rename, ← map_pow, ← map_mul, hZ]⟩
  | add p q hp hq =>
    obtain ⟨a, P, hP⟩ := hp
    obtain ⟨b, Q', hQ⟩ := hq
    refine ⟨a + b, P * MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) ^ b + Q' * MvPolynomial.rename (baseVariableEmbedding S) (denominatorPolynomial S h) ^ a, ?_⟩
    rw [map_add (chartEval S h), map_mul (chartEval S h), map_mul (chartEval S h), map_pow (chartEval S h), map_pow (chartEval S h)]
    exact ChartNormalization.pow_add_mul_add _ _ _ _ _ a b hP hQ
  | mul_X p j hp =>
    obtain ⟨N, Z, hZ⟩ := hp
    refine ⟨N, Z * MvPolynomial.X (Sum.inr (Sum.inr j)), ?_⟩
    rw [map_mul (chartEval S h), chartEval_X_inr_inr, ← hZ, mul_assoc]

variable {S}

theorem polynomialEmbedding_eq (p : S.ParameterPolynomialRing) : S.polynomialEmbed p = algebraMap (AmbientPolynomials S) S.AmbientFunctionField (MvPolynomial.rename (baseVariableEmbedding S) p) := rfl

theorem toFunctionField_C {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (p : S.ParameterPolynomialRing) :
    _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh (MvPolynomial.C (baseToChart S h p)) = S.polynomialEmbed p := by
  simp only [_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField, MvPolynomial.eval₂Hom_C, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.subringToField, RingHom.comp_apply]
  change _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.parameterAwayToField hh (algebraMap (S.LocalizedParameterRing h) _ (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) = S.polynomialEmbed p
  rw [_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.parameterAwayToField, IsLocalization.Away.lift_eq, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.awayToField_algebraMap]

theorem toFunctionField_chartEval {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (z : AmbientPolynomials S) :
    _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh (chartEval S h z) = algebraMap (AmbientPolynomials S) S.AmbientFunctionField z := by
  induction z using MvPolynomial.induction_on with
  | C c =>
    rw [chartEval, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, toFunctionField_C, polynomialEmbedding_eq,
      MvPolynomial.rename_C]
  | add p q hp hq => rw [map_add (chartEval S h), map_add (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh), hp, hq, map_add]
  | mul_X p v hp =>
    rw [map_mul (chartEval S h), map_mul (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh), hp, map_mul (algebraMap (AmbientPolynomials S) S.AmbientFunctionField)]
    congr 1
    rcases v with l | u | j
    · rw [chartEval_X]
      show _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh (MvPolynomial.C (baseToChart S h (MvPolynomial.X (Sum.inl l)))) = _
      rw [toFunctionField_C, polynomialEmbedding_eq, MvPolynomial.rename_X]; rfl
    · rw [chartEval_X]
      show _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh (S.chartParameter h) = _
      rw [_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField_parameter]
    · rw [chartEval_X_inr_inr, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField, MvPolynomial.eval₂Hom_X']

theorem eq_zero_of_toFunctionField_eq_zero {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (z : S.DilatationPolynomialRing h) (hz : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh z = 0) :
    z = 0 := by
  obtain ⟨N, Z, hZ⟩ := exists_denominator_chart S h z
  have h1 : algebraMap (AmbientPolynomials S) S.AmbientFunctionField Z = 0 := by rw [← toFunctionField_chartEval hh, ← hZ, map_mul, hz, mul_zero]
  have h2 : Z = 0 := (IsFractionRing.injective (AmbientPolynomials S) S.AmbientFunctionField) (h1.trans (map_zero (algebraMap (AmbientPolynomials S) S.AmbientFunctionField)).symm)
  rw [h2, map_zero, chartEval_rename, ← map_pow] at hZ
  have hu : IsUnit (((baseToChart S h (denominatorPolynomial S h) ^ N : S.chartDilatation h)) : Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) := by
    rw [Subalgebra.coe_pow]
    refine IsUnit.pow N ?_
    show IsUnit (algebraMap (S.LocalizedParameterRing h) _ (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) (MvPolynomial.rename Sum.inl h * S.parameterVariable)))
    rw [map_mul, map_mul]
    exact ((IsLocalization.Away.algebraMap_isUnit _).map _).mul (IsLocalization.Away.algebraMap_isUnit _)
  ext mo
  have h3 := congrArg (MvPolynomial.coeff mo) hZ
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply] at h3
  rw [MvPolynomial.coeff_zero_apply]
  have h4 := congrArg Subtype.val h3
  rw [Subalgebra.coe_mul] at h4
  exact (hu.mul_right_eq_zero).1 h4

theorem toFunctionField_injective {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) : Function.Injective (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh) :=
  (injective_iff_map_eq_zero (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh)).2 (eq_zero_of_toFunctionField_eq_zero hh)

theorem localizedMap_injective {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b ≠ 0) :
    Function.Injective (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb) := by
  rw [_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField, IsLocalization.Away.lift, IsLocalization.lift_injective_iff]
  intro x y
  constructor
  · intro e
    have e2 := congrArg (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb) e
    rwa [_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField_algebraMap, _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField_algebraMap] at e2
  · intro e
    rw [toFunctionField_injective hh e]

end
end Desingularization.FunctorialResolution.JetTubes.ChartNormalization

namespace Desingularization.FunctorialResolution.JetTubes
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
noncomputable section
namespace JetSetup
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
