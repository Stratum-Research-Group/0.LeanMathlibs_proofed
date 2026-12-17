import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ContractionFlows.PolynomialSubstitutionDivision
open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P]

lemma det_linearCoeff_ne_zero_of_constantCoeffDominates {β : σ → MvPowerSeries σ P} (hD : ConstantCoeffDominates (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)))) :
    (Matrix.of fun m l => coeff (Finsupp.single l 1) (β m)).det ≠ 0 := by
  have h := RingHom.map_det (constantCoeff (σ := σ) (R := P)) (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))
  have e : (constantCoeff (σ := σ) (R := P)).mapMatrix (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)) =
      Matrix.of fun m l => coeff (Finsupp.single l 1) (β m) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]
    simp
  rw [← e, ← h]
  exact hD.1

theorem exists_one_lt_radius_of_subst_eq_polynomial [IsAlgClosed P] [DecidableEq P] {S : Set P} (hS : S.Infinite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hSd : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖)
    {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {φ : σ → MvPowerSeries (Option σ) P} {C : ℝ}
    (hC : 1 ≤ C) (hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C)
    (hD : ConstantCoeffDominates (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))))
    (hinj : ∀ a a' : σ → P, (∀ m, ‖a m‖ < 1) → (∀ m, ‖a' m‖ < 1) →
        (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a') (hF : IsFlow β i lam φ)
    {u' : σ → PowerSeries P} (hu0 : ConstantCoeffsZero u') (hur : ∀ m, CoeffTendstoZero (u' m)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hub : ∀ m n, ‖PowerSeries.coeff n (u' m)‖ ≤ θ)
    {F : Polynomial P} {e' : ℕ} (he : F.natDegree = e' + 1) (hlead : ‖F.leadingCoeff‖ = 1)
    (hc : ∀ j, ‖F.coeff j‖ ≤ 1) (hF0 : F.coeff 0 = 0) (hF' : derivative F ≠ 0)
    (hsol : ∀ m, subst u' (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * (F : PowerSeries P) else 0) :
    ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m (e : ℕ), ‖coeff (Finsupp.single none e) (φ m)‖ * r ^ e ≤ ρ' := by
  have hC0 : 0 ≤ C := by linarith
  have hqb := coeffNormLeOneDegreeLe_powModCoeff F hlead hc
  have hFt : ∀ t : P, ‖t‖ ≤ 1 → ‖F.eval t‖ ≤ 1 := fun t ht => norm_eval_le_one_of_coeffNormLeOneDegreeLe (coeffNormLeOneDegreeLe_natDegree_of_norm_coeff_le_one hc) ht
  have hub1 : ∀ m, WeightedCoeffBounded 1 (u' m) θ := fun m n => by rw [one_pow, mul_one]; exact hub m n
  have hvan := divisionQuotient_eq_zero_of_subst_eq hS hS1 hSd hC0 hβ hinj hu0 hur hθ0 hθ1 hub he hlead hc hF0 hF' hsol
  set U0 : σ → PowerSeries P := fun m => divisionQuotient F (u' m) 0 with hU0def
  have hC' : ∀ m t, ‖t‖ ≤ 1 → evalPowerSeries t (u' m) = evalPowerSeries (F.eval t) (U0 m) := by
    intro m t ht
    rw [evalPowerSeries_eq_sum_divisionQuotient hqb he (hur m) ht (hFt t ht), Finset.sum_range_succ', Finset.sum_eq_zero, zero_add,
      pow_zero, mul_one]
    intro a ha
    rw [hvan m (a + 1) (by omega) (by simpa using ha)]
    simp [evalPowerSeries]
  have hU0z : ConstantCoeffsZero U0 := fun m => by
    have h0 : F.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hF0]
    have := hC' m 0 (by simp)
    rw [h0, evalPowerSeries_zero_eq_coeff_zero, evalPowerSeries_zero_eq_coeff_zero] at this
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← this,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hu0 m
  have hU0b : ∀ m n, ‖PowerSeries.coeff n (U0 m)‖ ≤ θ := fun m n => norm_coeff_divisionQuotient_le hqb hθ0 (hub m) 0 n
  have hU0r : ∀ m, CoeffTendstoZero (U0 m) := fun m => coeffTendstoZero_divisionQuotient hqb (hur m) 0
  have hU0b1 : ∀ m, WeightedCoeffBounded 1 (U0 m) θ := fun m n => by rw [one_pow, mul_one]; exact hU0b m n
  have hE : ∀ m, subst U0 (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
    intro m
    have hrsR : CoeffTendstoZero (PowerSeries.C (constantCoeff (β m)) +
        if m = i then PowerSeries.C lam * PowerSeries.X else 0) := by
      split_ifs
      · exact coeffTendstoZero_add (coeffTendstoZero_C _) (coeffTendstoZero_mul (coeffTendstoZero_C _) coeffTendstoZero_X)
      · simpa using coeffTendstoZero_C (constantCoeff (β m))
    have hG := eq_zero_of_evalPowerSeries_eq_zero_of_infinite (Bad := ∅) hS hS1 hSd
      (coeffTendstoZero_sub (coeffTendstoZero_subst hθ0 hθ1 hC0 hU0z hU0r hU0b1 (hβ m)) hrsR) Set.finite_empty
      (fun s hsS _ => by
        obtain ⟨hQd, hQl, hQc⟩ := natDegree_sub_C_and_norm_coeff_le_one he hlead hc hF0 (hS1 s hsS)
        obtain ⟨t, htr⟩ := IsAlgClosed.exists_root (F - Polynomial.C s) (by
          rw [degree_eq_natDegree (fun h => by rw [h, natDegree_zero] at hQd; omega), hQd]
          exact_mod_cast Nat.succ_ne_zero e')
        have ht1 : ‖t‖ ≤ 1 := norm_le_one_of_eval_eq_zero hQl hQc htr
        have hFts : F.eval t = s := by
          have := htr
          rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at this
          exact this
        rw [evalPowerSeries_sub (coeffTendstoZero_subst hθ0 hθ1 hC0 hU0z hU0r hU0b1 (hβ m)) hrsR (hS1 s hsS),
          ← evalTsum_evalPowerSeries_eq_evalPowerSeries_subst hU0z hU0r hθ0 hθ1 hU0b1 hC0 (hβ m) (hS1 s hsS)]
        have e1 : (fun m' => evalPowerSeries s (U0 m')) = fun m' => evalPowerSeries t (u' m') := by
          funext m'
          rw [hC' m' t ht1, hFts]
        rw [e1, evalTsum_evalPowerSeries_eq_evalPowerSeries_subst hu0 hur hθ0 hθ1 hub1 hC0 (hβ m) ht1, evalPowerSeries_subst_of_subst_eq hsol m ht1, hFts]
        split_ifs
        · rw [evalPowerSeries_add (coeffTendstoZero_C _) (coeffTendstoZero_mul (coeffTendstoZero_C _) coeffTendstoZero_X) (hS1 s hsS), evalPowerSeries_mul (coeffTendstoZero_C _) coeffTendstoZero_X (hS1 s hsS),
            evalPowerSeries_C, evalPowerSeries_C, evalPowerSeries_X, sub_self]
        · rw [add_zero, add_zero, evalPowerSeries_C, sub_self])
    exact sub_eq_zero.1 hG
  have hLz : ConstantCoeffsZero (lineSeries φ) := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lineSeries, Finsupp.single_zero,
      coeff_zero_eq_constantCoeff_apply]
    exact (hF.1 m).2
  have hUL : U0 = lineSeries φ := eq_of_subst_eq_of_det_ne_zero (det_linearCoeff_ne_zero_of_constantCoeffDominates hD) hU0z hLz fun m => by rw [hE m, subst_lineSeries_of_isFlow hF m]
  obtain ⟨r, ρ', hr, hρ', hb⟩ := exists_overconvergence_of_coeff_subst_eq_zero hC hβ hD hLz hθ0 hθ1
    (fun m n => by rw [← hUL]; exact hU0b m n) (fun m => by rw [← hUL]; exact hU0r m)
    (fun m d hd => by
      rw [subst_lineSeries_of_isFlow hF m, map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add]
      split_ifs
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero]
      · simp)
  exact ⟨r, ρ', hr, hρ', fun m e => by rw [← coeff_lineSeries]; exact hb m e⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
