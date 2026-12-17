import Desingularization.LogResolution.ContractionFlows.FirstOrderRemainder
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma weightedCoeffBounded_inv_of_mul_eq_one {r : ℝ} (hr : 0 < r) {φ ψ : PowerSeries P} (hφψ : φ * ψ = 1)
    (hc : PowerSeries.constantCoeff φ ≠ 0)
    (hφ : ∀ n, 1 ≤ n → ‖PowerSeries.coeff n φ‖ * r ^ n ≤ ‖PowerSeries.constantCoeff φ‖) :
    WeightedCoeffBounded r ψ ‖PowerSeries.constantCoeff φ‖⁻¹ := by
  set c := PowerSeries.constantCoeff φ with hcdef
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := congrArg (PowerSeries.coeff n) hφψ
    rw [PowerSeries.coeff_mul] at h1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_one,
        if_pos rfl] at h1
      have h0 : PowerSeries.coeff 0 ψ = c⁻¹ := by
        have h1' : c * PowerSeries.coeff 0 ψ = 1 := by simpa [hcdef] using h1
        exact eq_inv_of_mul_eq_one_right h1'
      rw [h0, norm_inv, pow_zero, mul_one]
    · rw [PowerSeries.coeff_one, if_neg hn.ne', ← Finset.add_sum_erase _ _
        (Finset.HasAntidiagonal.mem_antidiagonal.2 (show (0, n).1 + (0, n).2 = n from zero_add n))] at h1
      have hψn : PowerSeries.coeff n ψ = -c⁻¹ * ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
          PowerSeries.coeff x.1 φ * PowerSeries.coeff x.2 ψ := by
        have h2 : c * PowerSeries.coeff n ψ = -∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
            PowerSeries.coeff x.1 φ * PowerSeries.coeff x.2 ψ := by
          rw [eq_neg_iff_add_eq_zero]; simpa [hcdef] using h1
        rw [neg_mul, ← mul_neg, ← h2, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      have hS : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
          PowerSeries.coeff x.1 φ * PowerSeries.coeff x.2 ψ‖ * r ^ n ≤ 1 := by
        rw [← le_div_iff₀ (pow_pos hr n)]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
        obtain ⟨hx0, hx⟩ := Finset.mem_erase.1 hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx1 : 1 ≤ x.1 := by
          rcases Nat.eq_zero_or_pos x.1 with h | h
          · exfalso; apply hx0; ext <;> simp [h] <;> omega
          · exact h
        rw [le_div_iff₀ (pow_pos hr n), norm_mul, ← hx, pow_add]
        have a1 := hφ x.1 hx1
        have a2 := ih x.2 (by omega)
        calc ‖PowerSeries.coeff x.1 φ‖ * ‖PowerSeries.coeff x.2 ψ‖ * (r ^ x.1 * r ^ x.2)
            = (‖PowerSeries.coeff x.1 φ‖ * r ^ x.1) * (‖PowerSeries.coeff x.2 ψ‖ * r ^ x.2) := by ring
          _ ≤ ‖c‖ * ‖c‖⁻¹ := mul_le_mul a1 a2 (by positivity) hcn.le
          _ = 1 := mul_inv_cancel₀ hcn.ne'
      rw [hψn, norm_mul, norm_neg, norm_inv, mul_assoc]
      calc ‖c‖⁻¹ * (‖_‖ * r ^ n) ≤ ‖c‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hS (by positivity)
        _ = ‖c‖⁻¹ := mul_one _

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma weightedCoeffBounded_det {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C) (M : Matrix ι ι (PowerSeries P))
    (h : ∀ i j, WeightedCoeffBounded r (M i j) C) : WeightedCoeffBounded r M.det (C ^ Fintype.card ι) := by
  rw [Matrix.det_apply]
  refine weightedCoeffBounded_sum _ hr.le (by positivity) _ fun s _ => ?_
  have hp : WeightedCoeffBounded r (∏ i, M (s i) i) (C ^ Fintype.card ι) := by
    have hh := weightedCoeffBounded_prod Finset.univ hr (fun _ => C) (fun _ => by linarith) (fun i => M (s i) i)
      (fun i _ => h _ _)
    simpa [Finset.prod_const, Finset.card_univ] using hh
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact weightedCoeffBounded_neg hp

lemma weightedCoeffBounded_adjugate {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C) (M : Matrix ι ι (PowerSeries P))
    (h : ∀ i j, WeightedCoeffBounded r (M i j) C) (i j : ι) : WeightedCoeffBounded r (M.adjugate i j) (C ^ Fintype.card ι) := by
  rw [Matrix.adjugate_apply]
  refine weightedCoeffBounded_det hr hC _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · exact weightedCoeffBounded_one.mono hC
    · exact weightedCoeffBounded_zero r (by linarith)
  · exact h a b

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma linearTerm_sub_linearTerm (X Y Y' : σ → PowerSeries P) (G : MvPowerSeries σ P) :
    linearTerm X Y G - linearTerm X Y' G = linearTerm X (Y - Y') G := by
  simp only [linearTerm, ← Finset.sum_sub_distrib, Pi.sub_apply, mul_sub]

lemma exists_one_lt_mul_pow_le {θ θ1 : ℝ} (h : θ < θ1) (N : ℕ) : ∃ R : ℝ, 1 < R ∧ θ * R ^ N ≤ θ1 := by
  have ht : Tendsto (fun x : ℝ => θ * x ^ N) (𝓝[>] 1) (𝓝 (θ * 1 ^ N)) :=
    ((continuous_const.mul (continuous_pow N)).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, mul_one] at ht
  obtain ⟨R, hR1, hR2⟩ := ((ht.eventually (gt_mem_nhds h)).and self_mem_nhdsWithin).exists
  exact ⟨R, hR2, hR1.le⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
