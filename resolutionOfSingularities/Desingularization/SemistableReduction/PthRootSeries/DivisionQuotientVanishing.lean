import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PthRootSeries.LineSubstitution
open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P]

lemma coeffsNormLeOneDegreeLe_natDegree_of_norm_coeff_le_one {F : Polynomial P} (hc : ∀ j, ‖F.coeff j‖ ≤ 1) : CoeffsNormLeOneDegreeLe F.natDegree F := fun j =>
  ⟨hc j, fun h => coeff_eq_zero_of_natDegree_lt h⟩

lemma natDegree_sub_C_eq_and_norm_coeff_le_one {F : Polynomial P} {e' : ℕ} (he : F.natDegree = e' + 1) (hlead : ‖F.leadingCoeff‖ = 1)
    (hc : ∀ j, ‖F.coeff j‖ ≤ 1) (hF0 : F.coeff 0 = 0) {s : P} (hs : ‖s‖ ≤ 1) :
    (F - Polynomial.C s).natDegree = e' + 1 ∧ ‖(F - Polynomial.C s).leadingCoeff‖ = 1 ∧
      ∀ j, ‖(F - Polynomial.C s).coeff j‖ ≤ 1 := by
  refine ⟨by rw [natDegree_sub_C, he], ?_, fun j => ?_⟩
  · rw [leadingCoeff, natDegree_sub_C, coeff_sub, Polynomial.coeff_C, if_neg (by omega), sub_zero]
    exact hlead
  · rw [coeff_sub, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      rw [hF0, zero_sub, norm_neg]
      exact hs
    · rw [sub_zero]
      exact hc j

lemma tsumEval_subst_of_subst_eq_C_add {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {F : Polynomial P} {u' : σ → PowerSeries P}
    (hsol : ∀ m, subst u' (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * (F : PowerSeries P) else 0) (m : σ) {t : P} (ht : ‖t‖ ≤ 1) :
    tsumEval t (subst u' (β m)) = constantCoeff (β m) + if m = i then lam * F.eval t else 0 := by
  rw [hsol m]
  split_ifs
  · rw [tsumEval_add (coeffTendstoZero_C _) (coeffTendstoZero_mul (coeffTendstoZero_C _) (coeffTendstoZero_coe F)) ht, tsumEval_mul (coeffTendstoZero_C _) (coeffTendstoZero_coe F) ht, tsumEval_C, tsumEval_C,
      tsumEval_coe]
  · rw [add_zero, add_zero, tsumEval_C]

theorem divisionQuotient_eq_zero_of_subst_eq [IsAlgClosed P] [DecidableEq P] {S : Set P} (hS : S.Infinite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hSd : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖)
    {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {C : ℝ} (hC : 0 ≤ C) (hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C)
    (hinj : ∀ a a' : σ → P, (∀ m, ‖a m‖ < 1) → (∀ m, ‖a' m‖ < 1) →
        (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a')
    {u' : σ → PowerSeries P} (hu0 : ConstantCoeffsZero u') (hur : ∀ m, CoeffTendstoZero (u' m)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hub : ∀ m n, ‖PowerSeries.coeff n (u' m)‖ ≤ θ)
    {F : Polynomial P} {e' : ℕ} (he : F.natDegree = e' + 1) (hlead : ‖F.leadingCoeff‖ = 1)
    (hc : ∀ j, ‖F.coeff j‖ ≤ 1) (hF0 : F.coeff 0 = 0) (hF' : derivative F ≠ 0)
    (hsol : ∀ m, subst u' (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * (F : PowerSeries P) else 0) :
    ∀ m a, 1 ≤ a → a ≤ e' → divisionQuotient F (u' m) a = 0 := by
  have hqb := coeffsNormLeOneDegreeLe_powDivisionCoeff F hlead hc
  have hFt : ∀ t : P, ‖t‖ ≤ 1 → ‖F.eval t‖ ≤ 1 := fun t ht => norm_eval_le_one (coeffsNormLeOneDegreeLe_natDegree_of_norm_coeff_le_one hc) ht
  have hub1 : ∀ m, WeightedCoeffBound 1 (u' m) θ := fun m n => by rw [one_pow, mul_one]; exact hub m n
  set Bad : Set P := (((derivative F).roots.map F.eval).toFinset : Set P) with hBad
  have hA : ∀ s ∈ S, s ∉ Bad → ∀ m a, 1 ≤ a → a ≤ e' → tsumEval s (divisionQuotient F (u' m) a) = 0 := by
    intro s hsS hsB m a ha1 ha2
    have hb' : s ∉ (derivative F).roots.map F.eval := fun h => hsB (by simpa [hBad] using h)
    obtain ⟨hQd, hQl, hQc⟩ := natDegree_sub_C_eq_and_norm_coeff_le_one he hlead hc hF0 (hS1 s hsS)
    set T := (F - Polynomial.C s).roots.toFinset with hT
    have hcard : T.card = e' + 1 := by rw [hT, card_roots_sub_C_eq_natDegree (by omega) hF' hb', he]
    have hroot : ∀ t ∈ T, F.eval t = s ∧ ‖t‖ ≤ 1 := fun t htT => by
      have hne : F - Polynomial.C s ≠ 0 := fun h => by rw [h, natDegree_zero] at hQd; omega
      have h0 : (F - Polynomial.C s).eval t = 0 := by
        rw [hT, Multiset.mem_toFinset, mem_roots hne] at htT; exact htT
      refine ⟨?_, norm_le_one_of_eval_eq_zero hQl hQc h0⟩
      rw [eval_sub, eval_C, sub_eq_zero] at h0; exact h0
    have hx : ∀ t ∈ T, ∀ t' ∈ T, (fun m => tsumEval t (u' m)) = fun m => tsumEval t' (u' m) := by
      intro t ht t' ht'
      have hv : ∀ t ∈ T, ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => tsumEval t (u' m)) (β m) =
          constantCoeff (β m) + if m = i then lam * s else 0 := fun t ht m => by
        rw [evalAt_tsumEval_eq_tsumEval_subst hu0 hur hθ0 hθ1 hub1 hC (hβ m) (hroot t ht).2, tsumEval_subst_of_subst_eq_C_add hsol m (hroot t ht).2,
          (hroot t ht).1]
      refine hinj _ _ (fun m => lt_of_le_of_lt (norm_tsumEval_le hθ0 (hub m) (hroot t ht).2) hθ1)
        (fun m => lt_of_le_of_lt (norm_tsumEval_le hθ0 (hub m) (hroot t' ht').2) hθ1) fun m => ?_
      rw [hv t ht m, hv t' ht' m]
    obtain ⟨t0, ht0⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    set R : Polynomial P := ∑ b ∈ Finset.range (e' + 1),
      Polynomial.C (tsumEval s (divisionQuotient F (u' m) b)) * Polynomial.X ^ b - Polynomial.C (tsumEval t0 (u' m)) with hR
    have hRc : ∀ j, R.coeff j = (if j < e' + 1 then tsumEval s (divisionQuotient F (u' m) j) else 0) -
        if j = 0 then tsumEval t0 (u' m) else 0 := fun j => by
      rw [hR, coeff_sub, finsetSum_coeff, Polynomial.coeff_C]
      simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    have hRdeg : R.natDegree < T.card := by
      rw [hcard, Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have hj' : e' < j := by exact_mod_cast hj
      rw [hRc, if_neg (by omega), if_neg (by omega), sub_zero]
    have hR0 : R = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R T (fun t ht => ?_) hRdeg
      have h1 := tsumEval_eq_sum_tsumEval_divisionQuotient_mul_pow hqb he (hur m) (hroot t ht).2 (hFt t (hroot t ht).2)
      rw [(hroot t ht).1] at h1
      rw [hR, eval_sub, eval_finsetSum, eval_C, ← congrFun (hx t ht t0 ht0) m]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [h1, sub_self]
    have := hRc a
    rw [hR0, Polynomial.coeff_zero, if_pos (by omega), if_neg (by omega), sub_zero] at this
    exact this.symm
  intro m a ha1 ha2
  exact eq_zero_of_tsumEval_eq_zero_on_infinite hS hS1 hSd (coeffTendstoZero_divisionQuotient hqb (hur m) a) (by rw [hBad]; exact Finset.finite_toSet _)
    fun s hsS hsB => hA s hsS hsB m a ha1 ha2

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
