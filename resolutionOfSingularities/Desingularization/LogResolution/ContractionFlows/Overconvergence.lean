import Desingularization.LogResolution.ContractionFlows.StrictTruncation
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def truncLe (N : ℕ) (f : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun n => if n ≤ N then PowerSeries.coeff n f else 0

lemma coeff_truncLe (N n : ℕ) (f : PowerSeries P) :
    PowerSeries.coeff n (truncLe N f) = if n ≤ N then PowerSeries.coeff n f else 0 :=
  PowerSeries.coeff_mk _ _

lemma le_of_sq_le_sq_of_nonneg {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (h : x ^ 2 ≤ e ^ 2) : x ≤ e :=
  (pow_le_pow_iff_left₀ hx he two_ne_zero).1 h

theorem exists_overconvergence_of_coeff_subst_eq_zero {β : σ → MvPowerSeries σ P} {C : ℝ} (hC : 1 ≤ C)
    (hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C)
    (hD : ConstantCoeffDominates (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))))
    {U : σ → PowerSeries P} (hU0 : ConstantCoeffsZero U) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hUb : ∀ m n, ‖PowerSeries.coeff n (U m)‖ ≤ θ) (hUr : ∀ m, CoeffTendstoZero (U m))
    (hsol : ∀ m d, 2 ≤ d → PowerSeries.coeff d (subst U (β m)) = 0) :
    ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m n, ‖PowerSeries.coeff n (U m)‖ * r ^ n ≤ ρ' := by
  set D := Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)) with hDdef
  set d0 := constantCoeff D with hd0def
  have hd0 : d0 ≠ 0 := hD.1
  have hDb : ∀ I, ‖coeff I D‖ ≤ ‖d0‖ := hD.2
  have hd0p : 0 < ‖d0‖ := norm_pos_iff.2 hd0
  have hC0 : 0 ≤ C := by linarith
  have hCp : 0 < C := by linarith
  set Mi : ℝ := max (‖d0‖⁻¹ * C ^ Fintype.card σ) 1 with hMidef
  have hMi1 : 1 ≤ Mi := le_max_right _ _
  set ε : ℝ := 1 / (2 * C * Mi ^ 2) with hεdef
  have hεp : 0 < ε := by positivity
  set δ : ℝ := Mi * ε with hδdef
  have hδeq : δ = 1 / (2 * C * Mi) := by rw [hδdef, hεdef]; field_simp
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδeq, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hq : C * δ ^ 2 ≤ ε := by
    rw [hδeq, hεdef]; field_simp; nlinarith
  set η : ℝ := ε ^ 2 / C ^ 2 with hηdef
  have hηp : 0 < η := by positivity
  have hηC : C * η * C = ε ^ 2 := by rw [hηdef]; field_simp
  have hev : ∀ᶠ n in atTop, ∀ m, ‖PowerSeries.coeff n (U m)‖ ≤ η :=
    Filter.eventually_all.2 fun m => (hUr m).eventually (ge_mem_nhds hηp)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  set N := N0 + 1 with hNdef
  set θ1 : ℝ := (1 + θ) / 2 with hθ1def
  have hθθ1 : θ < θ1 := by rw [hθ1def]; linarith
  have hθ11 : θ1 < 1 := by rw [hθ1def]; linarith
  have hθ10 : 0 ≤ θ1 := by rw [hθ1def]; linarith
  obtain ⟨R, hR1, hRN⟩ := exists_one_lt_mul_pow_le hθθ1 N
  set r := Real.sqrt R with hrdef
  have hR0 : 0 < R := by linarith
  have hr2 : r ^ 2 = R := Real.sq_sqrt hR0.le
  have hr1 : 1 < r := by rw [hrdef, Real.lt_sqrt zero_le_one]; simpa using hR1
  have hr0 : 0 < r := by linarith
  have hrR : ∀ n, r ^ n ≤ R ^ n := fun n =>
    pow_le_pow_left₀ hr0.le (by nlinarith) n
  set V : σ → PowerSeries P := fun m => truncLe N (U m) with hVdef
  set W : σ → PowerSeries P := fun m => U m - V m with hWdef
  have hcV : ∀ m n, PowerSeries.coeff n (V m) = if n ≤ N then PowerSeries.coeff n (U m) else 0 :=
    fun m n => coeff_truncLe N n (U m)
  have hcW : ∀ m n, PowerSeries.coeff n (W m) = if n ≤ N then 0 else PowerSeries.coeff n (U m) :=
    fun m n => by rw [hWdef]; simp only; rw [map_sub, hcV]; split_ifs <;> simp
  have hV0 : ConstantCoeffsZero V := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcV, if_pos (Nat.zero_le _),
      PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hU0 m
  have hW0 : ConstantCoeffsZero W := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcW, if_pos (Nat.zero_le _)]
  have hVR : ∀ m, WeightedCoeffBounded R (V m) θ1 := fun m n => by
    rw [hcV]; split_ifs with h
    · calc ‖PowerSeries.coeff n (U m)‖ * R ^ n ≤ θ * R ^ N :=
            mul_le_mul (hUb m n) (pow_le_pow_right₀ hR1.le h) (by positivity) hθ0
        _ ≤ θ1 := hRN
    · simpa using hθ10
  have hVr : ∀ m, WeightedCoeffBounded r (V m) θ1 := fun m n =>
    le_trans (mul_le_mul_of_nonneg_left (hrR n) (norm_nonneg _)) (hVR m n)
  have hVr1 : ∀ m, WeightedCoeffBounded r (V m) 1 := fun m => (hVr m).mono hθ11.le
  have hV1 : ∀ m, WeightedCoeffBounded 1 (V m) 1 := fun m n => by
    rw [one_pow, mul_one, hcV]; split_ifs
    · exact (hUb m n).trans hθ.le
    · simp
  have hU1 : ∀ m, WeightedCoeffBounded 1 (U m) 1 := fun m n => by
    rw [one_pow, mul_one]; exact (hUb m n).trans hθ.le
  set E : σ → PowerSeries P := fun m => subst V (β m) - subst U (β m) with hEdef
  have hVU : ∀ s, WeightedCoeffBounded 1 (V s - U s) η := fun s n => by
    rw [one_pow, mul_one, map_sub, hcV]; split_ifs with h
    · simp [hηp.le]
    · rw [zero_sub, norm_neg]; exact hN0 n (by omega) s
  have hE1 : ∀ m, WeightedCoeffBounded 1 (E m) (C * η) := fun m =>
    weightedCoeffBounded_subst_sub one_pos hηp.le hC0 hV0 hU0 hV1 hU1 hVU (hβ m)
  have hEod : ∀ m, CoeffVanishBelow (N + 1) (E m) := fun m =>
    coeffVanishBelow_subst_sub hV0 hU0 (fun s n hn => by rw [map_sub, hcV, if_pos (by omega), sub_self]) (β m)
  have hsV : ∀ m, WeightedCoeffBounded R (subst V (β m)) C := fun m =>
    weightedCoeffBounded_subst hR0 hθ10 hC0 hV0 hVR fun I =>
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hθ10 hθ11.le)).trans (hβ m I)
  have hEr : ∀ m, WeightedCoeffBounded r (E m) ε := by
    intro m d
    by_cases hd : d ≤ N
    · rw [hEod m d (by omega), norm_zero, zero_mul]; exact hεp.le
    · have hcE : PowerSeries.coeff d (E m) = PowerSeries.coeff d (subst V (β m)) := by
        rw [hEdef]; simp only; rw [map_sub, hsol m d (by omega), sub_zero]
      have a1 := hE1 m d
      rw [one_pow, mul_one] at a1
      have a2 := hsV m d
      rw [← hcE] at a2
      apply le_of_sq_le_sq_of_nonneg (by positivity) hεp.le
      calc (‖PowerSeries.coeff d (E m)‖ * r ^ d) ^ 2
          = ‖PowerSeries.coeff d (E m)‖ * (‖PowerSeries.coeff d (E m)‖ * R ^ d) := by
            rw [← hr2, ← pow_mul, mul_comm 2 d, pow_mul]; ring
        _ ≤ (C * η) * C := mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = ε ^ 2 := hηC
  set A : σ → σ → PowerSeries P := fun m l => subst V (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β m)) with hAdef
  have hA : ∀ m l, WeightedCoeffBounded r (A m l) C := fun m l =>
    weightedCoeffBounded_subst hr0 zero_le_one hC0 hV0 hVr1 fun I => by
      rw [one_pow, mul_one]; exact norm_coeff_formalPartialDeriv_le l (hβ m) I
  set AM : Matrix σ σ (PowerSeries P) := Matrix.of A with hAMdef
  have hdetA : AM.det = subst V D := by
    have := RingHom.map_det (substAlgHom (R := P) hV0.hasSubst).toRingHom
      (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))
    rw [hDdef, ← coe_substAlgHom hV0.hasSubst]
    refine (this.trans ?_).symm
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hAMdef, hAdef,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  set Dv := subst V D with hDvdef
  have hDv0 : PowerSeries.constantCoeff Dv = d0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hDvdef, coeff_zero_subst hV0,
      coeff_zero_eq_constantCoeff_apply]
  have hDvr : WeightedCoeffBounded r Dv ‖d0‖ := weightedCoeffBounded_subst hr0 zero_le_one (norm_nonneg _) hV0 hVr1 fun I => by
    rw [one_pow, mul_one]; exact hDb I
  have hinv : Dv * Dv⁻¹ = 1 := PowerSeries.mul_inv_cancel Dv (by rw [hDv0]; exact hd0)
  have hDinv : WeightedCoeffBounded r Dv⁻¹ ‖d0‖⁻¹ := by
    have := weightedCoeffBounded_inv_of_mul_eq_one hr0 hinv (by rw [hDv0]; exact hd0) (fun n _ => by rw [hDv0]; exact hDvr n)
    rwa [hDv0] at this
  set B : σ → σ → PowerSeries P := fun m l => Dv⁻¹ * AM.adjugate m l with hBdef
  have hB : ∀ m l, WeightedCoeffBounded r (B m l) Mi := fun m l =>
    (weightedCoeffBounded_mul hr0 (by positivity) (by positivity) hDinv
      (weightedCoeffBounded_adjugate hr0 hC AM (fun i j => hA i j) m l)).mono (le_max_left _ _)
  have hVW : V + W = U := by funext m; simp [hWdef]
  have hAW : ∀ m, ∑ l, A m l * W l = -(E m + firstOrderRemainder V W (β m)) := fun m => by
    have : linearTerm V W (β m) = ∑ l, A m l * W l := rfl
    rw [← this]; simp only [firstOrderRemainder, hEdef, hVW]; ring
  have hWid : ∀ m, W m = -∑ l, B m l * (E l + firstOrderRemainder V W (β l)) := by
    have h2 : Matrix.mulVec AM W = -(fun l => E l + firstOrderRemainder V W (β l)) := funext fun m => by
      simp only [Matrix.mulVec, dotProduct, hAMdef, Matrix.of_apply, hAW m, Pi.neg_apply]
    have h1 : Matrix.mulVec AM.adjugate (Matrix.mulVec AM W) = AM.det • W := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    intro m
    have h3 := congrFun h1 m
    rw [h2, Matrix.mulVec_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hdetA] at h3
    calc W m = Dv⁻¹ * (Dv * W m) := by rw [← mul_assoc, mul_comm Dv⁻¹, hinv, one_mul]
      _ = Dv⁻¹ * -(Matrix.mulVec AM.adjugate fun l => E l + firstOrderRemainder V W (β l)) m := by rw [h3]
      _ = -∑ l, B m l * (E l + firstOrderRemainder V W (β l)) := by
        simp only [Matrix.mulVec, dotProduct, hBdef, mul_neg, Finset.mul_sum, mul_assoc]
  have hWr := weightedCoeffBounded_of_eq_neg_sum_mul_remainder hr0 hδ0 (by linarith) hεp.le (by linarith) hC0 hδdef.symm hq hβ hV0 hW0
    hVr1 hEr hB hWid
  refine ⟨r, max θ1 (1 / 2), hr1, max_lt hθ11 (by norm_num), fun m n => ?_⟩
  have e : U m = V m + W m := by rw [← hVW]; rfl
  rw [e]
  exact weightedCoeffBounded_add ((hVr m).mono (le_max_left _ _))
    ((hWr m).mono (hδ2.trans (le_max_right _ _))) hr0.le n

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
