import Desingularization.LogResolution.AdditivePolynomials.ResidueAutomorphism
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j}

lemma residueOfNormLeOne_sum_constantCoeff_mul {s : ℕ} (c : Fin s → integralSubring U) (m : Fin s → P) (hm : ∀ i, ‖m i‖ ≤ 1) :
    residueOfNormLeOne (∑ i, MvPowerSeries.constantCoeff (((c i : integralSubring U) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i) =
      ∑ i, constantCoeffResidueHom U (c i) * residueOfNormLeOne (m i) := by
  rw [residueOfNormLeOne_sum _ _ fun i _ => norm_mul_le_one (norm_constantCoeff_integralSubring_le_one U (c i)) (hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residueOfNormLeOne_mul (norm_constantCoeff_integralSubring_le_one U (c i)) (hm i), constantCoeffResidueHom_apply]

def IsCompatibleWithConstantCoeff (U : FramedSeriesSetting k p η j) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) : Prop :=
  ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
    ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
    ‖h y - ∑ i, MvPowerSeries.constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i‖ < 1

variable {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E} (Dh : IsometricAutomorphismData U E red φ₂)
  (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖)

lemma constantCoeffResidueHom_coeffLift (hU1 : IsCompatibleWithConstantCoeff U h Dh.H) (a : coeffValuationSubring U.K') :
    constantCoeffResidueHom U (Dh.cc a) = residueAutomorphism h hiso (residueOfNormLeOne ((a : U.K') : P)) := by
  have h1 := hU1 (algebraMapOfValuationSubring U a) 1 (fun _ => Dh.cc a) (fun _ => 1)
    (fun _ => ⟨(Dh.cc a).2, by simp⟩) (by simp [ofAdjoinRange_algebraMapOfValuationSubring, Dh.hcc])
  simp only [Finset.univ_unique, Finset.sum_singleton, OneMemClass.coe_one, mul_one] at h1
  rw [residueAutomorphism_residueOfNormLeOne h hiso (norm_coeffValuationSubring_le_one U.K' a), constantCoeffResidueHom_apply]
  refine residueOfNormLeOne_eq_of_norm_sub_lt_one (norm_constantCoeff_integralSubring_le_one U _) (by rw [hiso]; exact norm_coeffValuationSubring_le_one U.K' a) ?_
  rw [norm_sub_rev]; exact h1

lemma residueAutomorphism_eq_sum_of_norm_sub_lt_one (hU1 : IsCompatibleWithConstantCoeff U h Dh.H) (y : U.AA) (hy : ‖(y : P)‖ ≤ 1) {s : ℕ} (c : Fin s → integralSubring U)
    (m : Fin s → U.AA) (hm : ∀ i, ‖(m i : P)‖ ≤ 1)
    (hlt : ‖Dh.H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1) :
    residueAutomorphism h hiso (residueOfNormLeOne (y : P)) = ∑ i, constantCoeffResidueHom U (c i) * residueOfNormLeOne (m i : P) := by
  have h1 := hU1 y s (fun i => c i) m (fun i => ⟨(c i).2, hm i⟩) hlt
  rw [residueAutomorphism_residueOfNormLeOne h hiso hy, ← residueOfNormLeOne_sum_constantCoeff_mul c (fun i => (m i : P)) hm]
  exact residueOfNormLeOne_eq_of_norm_sub_lt_one (by rw [hiso]; exact hy)
    (norm_sum_le_one _ _ fun i _ => norm_mul_le_one (norm_constantCoeff_integralSubring_le_one U (c i)) (hm i)) h1

variable (hred : IsReductionHomOnIntegral U red)

lemma constantCoeffResidueHom_eq_prod_pow_and_ne_zero (w : Fin U.M → P) (hw : ∀ a, ‖w a‖ = 1)
    (hΘd : ∀ a, ((Dh.Θ a a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = MvPowerSeries.C (w a)) (α : Fin U.M →₀ ℕ) (t : integralSubring U)
    (ht : reductionHom hred t = ∏ a, (Dh.residueMatrix a a) ^ α a) :
    constantCoeffResidueHom U t = residueOfNormLeOne (∏ a, w a ^ α a) ∧ residueOfNormLeOne (∏ a, w a ^ α a) ≠ 0 := by
  have h1 : reductionHom hred t = reductionHom hred (∏ a, Dh.Θ a a ^ α a) := by
    rw [ht, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow]; rfl
  have hw1 : ∀ a, ‖w a ^ α a‖ ≤ 1 := fun a => by rw [norm_pow, hw, one_pow]
  refine ⟨?_, ?_⟩
  · rw [constantCoeffResidueHom_eq_of_reductionHom_eq hred h1, map_prod, residueOfNormLeOne_prod _ _ fun a _ => hw1 a]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow, residueOfNormLeOne_pow (hw a).le, constantCoeffResidueHom_apply, hΘd, MvPowerSeries.constantCoeff_C]
  · rw [Ne, residueOfNormLeOne_eq_zero_iff (norm_prod_le_one _ _ fun a _ => hw1 a), norm_prod]
    simp [hw]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
