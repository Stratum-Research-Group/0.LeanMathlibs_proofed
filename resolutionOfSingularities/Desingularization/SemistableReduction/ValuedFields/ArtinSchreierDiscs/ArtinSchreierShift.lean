import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.WittSeriesTower
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UnitRescaleCurve
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation Desingularization.SemistableReduction.RegularModels.UniversalSplitting Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma charP_mvPolynomial {Q : Type u} [Field Q] (p : ℕ) [CharP Q p] (σ : Type) : CharP (MvPowerSeries σ Q) p :=
  charP_of_injective_algebraMap (algebraMap Q (MvPowerSeries σ Q)).injective p

lemma residueClass_artinSchreier {p : ℕ} [Fact p.Prime] [CharP P p] {x : Fin j → P} (hx : IsInDomain x) (a : Fin j) {π : P}
    (hπ : ‖π‖ ≤ 1) (n : Fin j) : recenter x (artinSchreier p a π n : series j P) = artinSchreier p a π n := by
  haveI := charP_mvPolynomial (Q := P) p (Fin j)
  unfold artinSchreier
  split_ifs with h
  · have hc : ‖π ^ (p - 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
    have hXp : IntegralityCondition (X n ^ p : series j P) := isIntegral_pow (isIntegral_X n) p
    have hcX : IntegralityCondition (C (π ^ (p - 1)) * X n : series j P) := isIntegral_mul_coeff (isIntegral_C hc) (isIntegral_X n)
    obtain ⟨-, -, e3, -, -⟩ := recenter_ringHom hx hXp hcX 0 p
    obtain ⟨e1, -, -, -, e5⟩ := recenter_ringHom hx (isIntegral_C hc) (isIntegral_X n) (π ^ (p - 1)) p
    obtain ⟨-, -, -, e4, -⟩ := recenter_ringHom hx (isIntegral_X n) (isIntegral_X n) 0 p
    have E : comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (X n ^ p - C (π ^ (p - 1)) * X n : series j P) =
        (X n ^ p - C (π ^ (p - 1)) * X n) + C (x n ^ p - π ^ (p - 1) * x n) := by
      rw [e3, e4, e1, e5, comp_X]
      simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]
      rw [add_pow_char, ← map_pow, map_sub, map_mul]
      ring
    rw [recenter, ← rescale_constantCoeff_comp_recenter hx (rescale_isIntegral_bounded (isIntegral_sub hXp hcX)), E, map_add]
    have : constantCoeff (X n ^ p - C (π ^ (p - 1)) * X n : series j P) = 0 := by
      simp [(Fact.out : p.Prime).pos.ne']
    rw [this, zero_add, constantCoeff_C, add_sub_cancel_right]
  · exact (recenter_X hx n).1

lemma artinSchreier_shift {p : ℕ} [Fact p.Prime] [CharP P p] {π : P} {H e y : PowerSeries P} (h : IsUniversallySplit p π H e y) :
    IsUniversallySplit p π (H - PowerSeries.C (PowerSeries.constantCoeff H)) e (y - PowerSeries.C (PowerSeries.constantCoeff y)) := by
  obtain ⟨he0, heI, heu, he1, hyI, hyeq, hU⟩ := h
  haveI := charP_mvPolynomial (Q := P) p Unit
  set y0 := PowerSeries.constantCoeff y
  set H0 := PowerSeries.constantCoeff H
  have hy0 : ‖y0‖ ≤ 1 := by have := hyI 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hc0 : y0 ^ p - π ^ (p - 1) * y0 = H0 := by
    have := congrArg PowerSeries.constantCoeff hyeq
    rw [constantCoeff_subst_powerSeries he0] at this
    simpa using this
  have hsub : PowerSeries.subst e (H - PowerSeries.C H0) = PowerSeries.subst e H - PowerSeries.C H0 := by
    rw [PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero he0), PowerSeries.subst_C]
    rfl
  refine ⟨he0, heI, heu, he1, isIntegral_sub hyI (isIntegral_C hy0), ?_, ?_⟩
  · rw [hsub, ← hyeq, sub_pow_char, ← map_pow, ← hc0, map_sub, map_mul, map_pow]
    ring
  intro Q _ _ i hi σ _ x f hx hx0 hf hf0 hxf
  haveI : CharP Q p := charP_of_injective_ringHom i.injective p
  haveI := charP_mvPolynomial (Q := Q) p σ
  have hiy0 : ‖i y0‖ ≤ 1 := by rw [hi]; exact hy0
  have hx0' : constantCoeff x = 0 := by
    rw [hx0]; simp [y0]
  obtain ⟨θ, hθI, hθ0, hθe, hθy⟩ := hU Q i hi σ (x + C (i y0)) f (isIntegral_add hx (isIntegral_C hiy0))
    (by rw [map_add, hx0', constantCoeff_C, zero_add]) hf hf0 (by
      rw [add_pow_char, ← map_pow]
      have h2 : PowerSeries.subst f (PowerSeries.map i H) =
          PowerSeries.subst f (PowerSeries.map i (H - PowerSeries.C H0)) + C (i H0) := by
        rw [map_sub, PowerSeries.map_C, PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero hf0),
          PowerSeries.subst_C]
        simp
      rw [h2, ← hxf, ← hc0]
      simp only [map_pow, map_mul, map_sub]
      ring)
  refine ⟨θ, hθI, hθ0, hθe, ?_⟩
  rw [map_sub, PowerSeries.map_C, PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero hθ0),
    PowerSeries.subst_C, hθy]
  simp

def IsAdmissible (F : Fin j → series j P) (U u : Fin j → PowerSeries P) (A : PowerSeries P) : Prop :=
  (∀ m, IntegralityCondition (u m) ∧ PowerSeries.constantCoeff (u m) = 0) ∧ IntegralityCondition A ∧ PowerSeries.constantCoeff A = 0 ∧
  ∀ S₀ : P, ‖S₀‖ < 1 → IsLeaf (fun m => recenter (fun l => valuation S₀ (u l)) (F m)) (fun m => rescale (valuation S₀ A) (U m))
    (fun m => rescale S₀ (u m)) (rescale S₀ A)

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
