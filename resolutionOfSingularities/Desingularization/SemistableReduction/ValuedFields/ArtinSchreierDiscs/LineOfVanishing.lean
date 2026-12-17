import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.VanishingQuotient
open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P]

lemma det_jacobian_zero_ne_zero {β : σ → MvPowerSeries σ P} (hD : HasConstantNorm (Matrix.det (Matrix.of fun a b => pairing b (β a)))) :
    (Matrix.of fun m l => coeff (Finsupp.single l 1) (β m)).det ≠ 0 := by
  have h := RingHom.map_det (MvPowerSeries.constantCoeff (σ := σ) (R := P)) (Matrix.of fun a b => pairing b (β a))
  have e : (MvPowerSeries.constantCoeff (σ := σ) (R := P)).mapMatrix (Matrix.of fun a b => pairing b (β a)) =
      Matrix.of fun m l => coeff (Finsupp.single l 1) (β m) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
  rw [← e, ← h]; exact hD.1

theorem exists_line_of_vanishing [IsAlgClosed P] [DecidableEq P] {S : Set P} (hS : S.Infinite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hSd : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖)
    {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {φ : σ → MvPowerSeries (Option σ) P} {C : ℝ}
    (hC : 1 ≤ C) (hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C)
    (hD : HasConstantNorm (Matrix.det (Matrix.of fun a b => pairing b (β a))))
    (hinj : ∀ a a' : σ → P, (∀ m, ‖a m‖ < 1) → (∀ m, ‖a' m‖ < 1) →
        (∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt a (β m) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.evalAt a' (β m)) → a = a') (hF : IsFlow β i lam φ)
    {u' : σ → PowerSeries P} (hu0 : zeroSet u') (hur : ∀ m, restriction (u' m)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hub : ∀ m n, ‖PowerSeries.coeff n (u' m)‖ ≤ θ)
    {F : Polynomial P} {e' : ℕ} (he : F.natDegree = e' + 1) (hlead : ‖F.leadingCoeff‖ = 1)
    (hc : ∀ j, ‖F.coeff j‖ ≤ 1) (hF0 : F.coeff 0 = 0) (hF' : derivative F ≠ 0)
    (hsol : ∀ m, subst u' (β m) = PowerSeries.C (MvPowerSeries.constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * (F : PowerSeries P) else 0) :
    ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m (e : ℕ), ‖coeff (Finsupp.single none e) (φ m)‖ * r ^ e ≤ ρ' := by
  have hC0 : 0 ≤ C := by linarith
  have hqb := hasBoundedCoeffs_of_bound F hlead hc
  have hFt : ∀ t : P, ‖t‖ ≤ 1 → ‖F.eval t‖ ≤ 1 := fun t ht => norm_eval_le_one (hasBoundedCoeffs_of_coeff hc) ht
  have hub1 : ∀ m, bound 1 (u' m) θ := fun m n => by rw [one_pow, mul_one]; exact hub m n
  have hvan := quotient_vanishes hS hS1 hSd hC0 hβ hinj hu0 hur hθ0 hθ1 hub he hlead hc hF0 hF' hsol
  set U0 : σ → PowerSeries P := fun m => IsUniformlyBounded F (u' m) 0 with hU0def
  have hC' : ∀ m t, ‖t‖ ≤ 1 → evalAt t (u' m) = evalAt (F.eval t) (U0 m) := by
    intro m t ht
    rw [eval_div hqb he (hur m) ht (hFt t ht), Finset.sum_range_succ', Finset.sum_eq_zero, zero_add,
      pow_zero, mul_one]
    intro a ha
    rw [hvan m (a + 1) (by omega) (by simpa using ha)]
    simp [evalAt]
  have hU0z : zeroSet U0 := fun m => by
    have h0 : F.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hF0]
    have := hC' m 0 (by simp)
    rw [h0, eval_at_zero, eval_at_zero] at this
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← this, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hu0 m
  have hU0b : ∀ m n, ‖PowerSeries.coeff n (U0 m)‖ ≤ θ := fun m n => norm_unitFactor_le hqb hθ0 (hub m) 0 n
  have hU0r : ∀ m, restriction (U0 m) := fun m => unitFactor_vanishes hqb (hur m) 0
  have hU0b1 : ∀ m, bound 1 (U0 m) θ := fun m n => by rw [one_pow, mul_one]; exact hU0b m n
  have hE : ∀ m, subst U0 (β m) = PowerSeries.C (MvPowerSeries.constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
    intro m
    have hrsR : restriction (PowerSeries.C (MvPowerSeries.constantCoeff (β m)) +
        if m = i then PowerSeries.C lam * PowerSeries.X else 0) := by
      split_ifs
      · exact isRestricted_add (isRestricted_C _) (isRestricted_mul (isRestricted_C _) isRestricted_X)
      · simpa using isRestricted_C (MvPowerSeries.constantCoeff (β m))
    have hG := eq_zero_of_vanishes (Bad := ∅) hS hS1 hSd
      (isRestricted_sub (isRestricted_subst hθ0 hθ1 hC0 hU0z hU0r hU0b1 (hβ m)) hrsR) Set.finite_empty
      (fun s hsS _ => by
        obtain ⟨hQd, hQl, hQc⟩ := polynomial_bounds he hlead hc hF0 (hS1 s hsS)
        obtain ⟨t, htr⟩ := IsAlgClosed.exists_root (F - Polynomial.C s) (by
          rw [degree_eq_natDegree (fun h => by rw [h, natDegree_zero] at hQd; omega), hQd]
          exact_mod_cast Nat.succ_ne_zero e')
        have ht1 : ‖t‖ ≤ 1 := norm_le_one_of_isRoot hQl hQc htr
        have hFts : F.eval t = s := by
          have := htr; rw [IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at this; exact this
        rw [eval_sub (isRestricted_subst hθ0 hθ1 hC0 hU0z hU0r hU0b1 (hβ m)) hrsR (hS1 s hsS),
          ← eval_subst hU0z hU0r hθ0 hθ1 hU0b1 hC0 (hβ m) (hS1 s hsS)]
        have e1 : (fun m' => evalAt s (U0 m')) = fun m' => evalAt t (u' m') := by
          funext m'; rw [hC' m' t ht1, hFts]
        rw [e1, eval_subst hu0 hur hθ0 hθ1 hub1 hC0 (hβ m) ht1, eval_solution hsol m ht1, hFts]
        split_ifs
        · rw [eval_add (isRestricted_C _) (isRestricted_mul (isRestricted_C _) isRestricted_X) (hS1 s hsS), eval_mul (isRestricted_C _) isRestricted_X (hS1 s hsS),
            eval_C, eval_C, eval_X, sub_self]
        · rw [add_zero, add_zero, eval_C, sub_self])
    exact sub_eq_zero.1 hG
  have hLz : zeroSet (linearTerm φ) := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_linearPart, Finsupp.single_zero,
      coeff_zero_eq_constantCoeff_apply]; exact (hF.1 m).2
  have hUL : U0 = linearTerm φ := subst_injective (det_jacobian_zero_ne_zero hD) hU0z hLz fun m => by rw [hE m, exists_solution_on_line hF m]
  obtain ⟨r, ρ', hr, hρ', hb⟩ := isRestricted_of_overconvergent hC hβ hD hLz hθ0 hθ1
    (fun m n => by rw [← hUL]; exact hU0b m n) (fun m => by rw [← hUL]; exact hU0r m)
    (fun m d hd => by
      rw [exists_solution_on_line hF m, map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add]
      split_ifs
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero]
      · simp)
  exact ⟨r, ρ', hr, hρ', fun m e => by rw [← coeff_linearPart]; exact hb m e⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
