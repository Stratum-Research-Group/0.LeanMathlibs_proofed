import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.AdmissibilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ChainSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.IntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IntegralClosureSuprema
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationBall (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (c : ℝ) (hc : 0 ≤ c) : Ideal O where
  carrier := {y | (Vp.v y : ℝ) ≤ c}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    calc (Vp.v (x + y) : ℝ) ≤ max (Vp.v x : ℝ) (Vp.v y) := by exact_mod_cast Vp.v.map_add x y
      _ ≤ c := max_le hx hy
  zero_mem' := by simp [hc]
  smul_mem' b x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, NNReal.coe_mul] at *
    calc (Vp.v b : ℝ) * Vp.v x ≤ 1 * c :=
          mul_le_mul (by exact_mod_cast Vp.le_one b) hx (by positivity) zero_le_one
      _ = c := one_mul c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_mono (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {A B : Ideal O} (h : A ≤ B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp B :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_le Vp fun _ ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_valuationSup Vp (h ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_pow (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (A : Ideal O) (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp (A ^ n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp A ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_top Vp
  | succ n ih => rw [pow_succ, pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_mul, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_integralClosureIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Type u} [CommRing B] (η : B →+* O) (J : Ideal B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal J).map η) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp (J.map η) := by
  apply le_antisymm
  · have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_nonneg Vp (J.map η)
    have hle : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal J).map η ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationBall Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp (J.map η)) hm := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (J.map η) (η x) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff J x).mp hx).map η
      have h2 : Vp.v (η x) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp (J.map η)).toNNReal :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_of_integralDependence Vp.v Vp.le_one
          (fun b hb => (Real.le_toNNReal_iff_coe_le hm).mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_valuationSup Vp hb)) h1
      show (Vp.v (η x) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup Vp (J.map η)
      exact (Real.le_toNNReal_iff_coe_le hm).mp h2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_le Vp fun _ ha => hle ha
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_mono Vp (Ideal.map_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal J))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.integralClosurePowNormExists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IntegralClosurePowNormExists.{u} p := by
  intro Y I a ha
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (I ^ a) 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.isIntegrallyClosed_integralClosurePow_one _, ?_, fun O _ _ _ Vp ρ => ?_⟩
  · intro y hy
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.support_pow_subset I a
      (Scheme.IdealSheafData.support_antitone (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.le_integralClosurePow_one (I ^ a)) hy)
  · obtain ⟨U, η, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_eq_valuationSup Vp ρ
    rw [h, h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal, pow_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_integralClosureIdeal, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
      Ideal.map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.valuationSup_pow]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IntegralClosureSuprema
