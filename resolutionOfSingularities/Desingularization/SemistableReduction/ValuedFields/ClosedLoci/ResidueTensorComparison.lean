import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LipschitzEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j p : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

lemma supNorm_le_of_mem_ball {f : series j P} (hf : IsBounded f) (K : Fin j → Fin p) :
    supNorm (fieldGenerator f K ^ p) ≤ supNorm f := by
  have hp := (Fact.out : p.Prime)
  have hb := valuation_coeff_bounded hf K
  rw [supNorm_pow hb]
  have hr0 : 0 ≤ supNorm f ^ ((p : ℝ)⁻¹) := Real.rpow_nonneg (supNorm_nonneg f) _
  have hr : (supNorm f ^ ((p : ℝ)⁻¹)) ^ p = supNorm f :=
    Real.rpow_inv_natCast_pow (supNorm_nonneg f) hp.ne_zero
  have hle : supNorm (fieldGenerator f K) ≤ supNorm f ^ ((p : ℝ)⁻¹) := supNorm_le hr0 fun J => by
    refine le_of_pow_le_pow_left₀ hp.ne_zero hr0 ?_
    rw [hr, coeff_reduction, ← norm_pow]
    have : ((frobeniusEquiv P p).symm (coeff (toField K + p • J) f)) ^ p
        = coeff (toField K + p • J) f := by
      have := (frobeniusEquiv P p).apply_symm_apply (coeff (toField K + p • J) f)
      rwa [frobeniusEquiv_apply, frobenius_def] at this
    rw [this]
    exact norm_coeff_le_supNorm hf _
  exact (pow_le_pow_left₀ (supNorm_nonneg _) hle p).trans hr.le

end

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : GlobalFrame p j P)

noncomputable def residueTensor (δ : Fin j → G.O) : Fin j → series j G.E :=
  fun m => G.taylor (G.ψ (δ m)) - C (G.ψ (G.u m))

lemma isBounded_taylor_of_le (x : G.E) : IsBounded (G.taylor x) := ⟨‖x‖, G.taylor_le x⟩

lemma supNorm_taylor_le (x : G.E) : supNorm (G.taylor x) ≤ ‖x‖ := supNorm_le (norm_nonneg x) (G.taylor_le x)

lemma norm_psi_sub_unit_lt (δ : Fin j → G.O) (m : Fin j) :
    ‖G.ψ (δ m) - G.ψ (G.u m)‖ = supNorm ((δ m : series j P) - X m) := by
  rw [← map_sub, G.iso, ← G.u_eq m]; rfl

lemma isAdmissible_taylor (δ : Fin j → G.O) {ρ : ℝ} (hρ1 : ρ ≤ 1) (hδ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (δ m : series j P))
    (hd : ∀ m, supNorm ((δ m : series j P) - X m) ≤ ρ) : IsAdmissible ρ (residueTensor G δ) := fun m => by
  have hc : ‖constantCoeff (residueTensor G δ m)‖ ≤ ρ := by
    rw [residueTensor, map_sub, G.taylor_coeff, constantCoeff_C, norm_psi_sub_unit_lt]; exact hd m
  refine ⟨fun I => ?_, hc⟩
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply]; exact hc.trans hρ1
  · rw [residueTensor, map_sub, coeff_C, if_neg hI, sub_zero]
    exact (G.taylor_le _ I).trans (by rw [G.iso]; exact supNorm_le zero_le_one (hδ m))

noncomputable def residueLinearMap (T : Fin j → series j G.E) {ρ : ℝ} (hT : IsAdmissible ρ T) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    G.O →+* series j G.E where
  toFun f := comparison T (G.taylor (G.ψ f))
  map_one' := by simp only [map_one]; exact comp_one T
  map_mul' f g := by
    simp only [map_mul]; exact comp_mul hT hρ0 hρ1 (isBounded_taylor_of_le G _) (isBounded_taylor_of_le G _)
  map_zero' := by simp only [map_zero]; exact comp_zero T
  map_add' f g := by
    simp only [map_add]; exact comp_add hT hρ0 hρ1 (isBounded_taylor_of_le G _) (isBounded_taylor_of_le G _)

noncomputable def residueComparison (δ : Fin j → G.O) {ρ : ℝ} (hA : IsAdmissible ρ (fun m => (δ m : series j P)))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : G.O →+* G.O where
  toFun f := ⟨comparison (fun m => (δ m : series j P)) f,
    (G.O_eq _).2 (hasBoundedCoeffs_comp hA hρ0 hρ1.le ((G.O_eq _).1 f.2))⟩
  map_one' := Subtype.ext (show comparison _ (1 : series j P) = 1 from comp_one _)
  map_mul' f g := Subtype.ext (show comparison _ ((f : series j P) * (g : series j P)) = comparison _ (f : series j P) * comparison _ (g : series j P)
    from comp_mul hA hρ0 hρ1 ((G.O_eq _).1 f.2) ((G.O_eq _).1 g.2))
  map_zero' := Subtype.ext (show comparison _ (0 : series j P) = 0 from comp_zero _)
  map_add' f g := Subtype.ext (show comparison _ ((f : series j P) + (g : series j P)) = comparison _ (f : series j P) + comparison _ (g : series j P)
    from comp_add hA hρ0 hρ1 ((G.O_eq _).1 f.2) ((G.O_eq _).1 g.2))

lemma comp_zero_eq_unit (δ : Fin j → G.O) {ρ : ℝ} (hA : IsAdmissible ρ (fun m => (δ m : series j P)))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : Fin j) : residueComparison G δ hA hρ0 hρ1 (G.u m) = δ m :=
  Subtype.ext (by
    show comparison (fun m => (δ m : series j P)) ((G.u m : G.O) : series j P) = (δ m : series j P)
    rw [G.u_eq, comp_X])

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberExtension
