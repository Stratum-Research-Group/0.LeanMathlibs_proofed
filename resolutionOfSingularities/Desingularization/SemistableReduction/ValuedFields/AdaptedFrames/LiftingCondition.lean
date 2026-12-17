import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ValuationHeight
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j}

lemma residue_sum_const {s : ℕ} (c : Fin s → integralSubring U) (m : Fin s → P) (hm : ∀ i, ‖m i‖ ≤ 1) :
    restrictScalars (∑ i, MvPowerSeries.constantCoeff (((c i : integralSubring U) : U.O) : series j P) * m i) =
      ∑ i, differential U (c i) * restrictScalars (m i) := by
  rw [residue_sum _ _ fun i _ => norm_mul_le_one (const_le U (c i)) (hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residue_mul (const_le U (c i)) (hm i), differential_apply]

def LiftingCondition (U : UnitData k p η j) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) : Prop :=
  ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c i : series j P) ∧ ‖(m i : P)‖ ≤ 1) →
    ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
    ‖h y - ∑ i, MvPowerSeries.constantCoeff (c i : series j P) * m i‖ < 1

variable {E : Type u} [Field E] {red : U.O → E} {φ₂ : residue U.K' →+* E} (Dh : LiftingData U E red φ₂)
  (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖)

lemma differential_const (hU1 : LiftingCondition U h Dh.H) (a : valuationField U.K') :
    differential U (Dh.cc a) = heightBound h hiso (restrictScalars ((a : U.K') : P)) := by
  have h1 := hU1 (algebraInclusion U a) 1 (fun _ => Dh.cc a) (fun _ => 1)
    (fun _ => ⟨(Dh.cc a).2, by simp⟩) (by simp [algebraInclusion_comp_inclusion, Dh.hcc])
  simp only [Finset.univ_unique, Finset.sum_singleton, OneMemClass.coe_one, mul_one] at h1
  rw [residue_le_bound h hiso (norm_uniformizer_pow U.K' a), differential_apply]
  refine residue_congr (const_le U _) (by rw [hiso]; exact norm_uniformizer_pow U.K' a) ?_
  rw [norm_sub_rev]; exact h1

lemma residue_sum_eq (hU1 : LiftingCondition U h Dh.H) (y : U.AA) (hy : ‖(y : P)‖ ≤ 1) {s : ℕ} (c : Fin s → integralSubring U)
    (m : Fin s → U.AA) (hm : ∀ i, ‖(m i : P)‖ ≤ 1)
    (hlt : ‖Dh.H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1) :
    heightBound h hiso (restrictScalars (y : P)) = ∑ i, differential U (c i) * restrictScalars (m i : P) := by
  have h1 := hU1 y s (fun i => c i) m (fun i => ⟨(c i).2, hm i⟩) hlt
  rw [residue_le_bound h hiso hy, ← residue_sum_const c (fun i => (m i : P)) hm]
  exact residue_congr (by rw [hiso]; exact hy)
    (norm_sum_le_one _ _ fun i _ => norm_mul_le_one (const_le U (c i)) (hm i)) h1

variable (hred : HasGoodReduction U red)

lemma differential_diagonal (w : Fin U.M → P) (hw : ∀ a, ‖w a‖ = 1)
    (hΘd : ∀ a, ((Dh.Θ a a : U.O) : series j P) = MvPowerSeries.C (w a)) (α : Fin U.M →₀ ℕ) (t : integralSubring U)
    (ht : reduceIntegralSubring hred t = ∏ a, (Dh.generator a a) ^ α a) :
    differential U t = restrictScalars (∏ a, w a ^ α a) ∧ restrictScalars (∏ a, w a ^ α a) ≠ 0 := by
  have h1 : reduceIntegralSubring hred t = reduceIntegralSubring hred (∏ a, Dh.Θ a a ^ α a) := by
    rw [ht, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow]; rfl
  have hw1 : ∀ a, ‖w a ^ α a‖ ≤ 1 := fun a => by rw [norm_pow, hw, one_pow]
  refine ⟨?_, ?_⟩
  · rw [differential_eq hred h1, map_prod, residue_prod _ _ fun a _ => hw1 a]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow, residue_pow (hw a).le, differential_apply, hΘd, MvPowerSeries.constantCoeff_C]
  · rw [Ne, residue_eq_zero_iff (norm_prod_le_one _ _ fun a _ => hw1 a), norm_prod]
    simp [hw]
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
