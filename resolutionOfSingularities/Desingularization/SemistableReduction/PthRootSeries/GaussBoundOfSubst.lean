import Desingularization.SemistableReduction.PthRootSeries.GaussBound
import Desingularization.CompleteValuedFields.SupNormMul
open Filter MvPowerSeries
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.GaussBound
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma norm_finsum_mul_le {ι : Type*} (t : ι → P) (hfin : (Function.support t).Finite) {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (h : ∀ i, ‖t i‖ * c ≤ C) : ‖∑ᶠ i, t i‖ * c ≤ C := by
  rw [finsum_eq_sum t hfin]
  exact norm_sum_mul_le _ _ hc hC fun i _ => h i

lemma coeff_subst_eq_finsum_and_support_finite {ζ : Fin j → PowerSeries P} (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0)
    (F : MvPowerSeries (Fin j) P) (n : ℕ) :
    PowerSeries.coeff n (subst ζ F : PowerSeries P) =
      ∑ᶠ d : Fin j →₀ ℕ, coeff d F • PowerSeries.coeff n (d.prod fun m e => ζ m ^ e) ∧
    (Function.support fun d : Fin j →₀ ℕ =>
      coeff d F • PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)).Finite := by
  have ha : HasSubst ζ := hasSubst_of_constantCoeff_zero hζ0
  have hc : ∀ f : PowerSeries P, PowerSeries.coeff n f = coeff (Finsupp.single () n) f :=
    fun f => by rw [PowerSeries.coeff_def (s := Finsupp.single () n) (by simp)]
  simp only [hc]
  exact ⟨coeff_subst ha F _, coeff_subst_finite ha F _⟩

lemma gaussBound_finsuppProd_pow {ζ : Fin j → PowerSeries P} {r s : ℝ} (hr : 0 ≤ r) (hG : ∀ m, GaussBound (ζ m) r s)
    (d : Fin j →₀ ℕ) : GaussBound (d.prod fun m e => ζ m ^ e) r (s ^ d.degree) := by
  unfold Finsupp.prod
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact gaussBound_prod _ _ _ hr fun m _ => gaussBound_pow hr (hG m) _

lemma coeffTendstoZeroOnClosedDisc_finsuppProd_pow {ζ : Fin j → PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hζ : ∀ m, CoeffTendstoZeroOnClosedDisc (ζ m) r)
    (d : Fin j →₀ ℕ) : CoeffTendstoZeroOnClosedDisc (d.prod fun m e => ζ m ^ e) r := by
  unfold Finsupp.prod
  exact coeffTendstoZeroOnClosedDisc_prod _ _ hr fun m _ => coeffTendstoZeroOnClosedDisc_pow hr (hζ m) _

theorem coeffTendstoZeroOnClosedDisc_subst_and_norm_coeff_le {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 < s) (hs : s < 1)
    {ζ : Fin j → PowerSeries P} (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0)
    (hζ : ∀ m, CoeffTendstoZeroOnClosedDisc (ζ m) r) (hG : ∀ m n, ‖PowerSeries.coeff n (ζ m)‖ * r ^ n ≤ s)
    {F : MvPowerSeries (Fin j) P} (hF : CoeffsNormLeOne F) :
    CoeffTendstoZeroOnClosedDisc (subst ζ F : PowerSeries P) r ∧
      ∀ n, (0 < n ∨ constantCoeff F = 0) →
        ‖PowerSeries.coeff n (subst ζ F : PowerSeries P)‖ * r ^ n ≤ s := by
  have hGB : ∀ m, GaussBound (ζ m) r s := hG
  have hterm : ∀ (d : Fin j →₀ ℕ) n,
      ‖coeff d F • PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)‖ * r ^ n ≤
        ‖PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)‖ * r ^ n := fun d n => by
    rw [smul_eq_mul, norm_mul, mul_assoc]
    calc _ ≤ 1 * (‖PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)‖ * r ^ n) :=
          mul_le_mul_of_nonneg_right (hF d) (by positivity)
      _ = _ := one_mul _
  constructor
  · rw [coeffTendstoZeroOnClosedDisc_iff hr]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hs
    set T := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) K).toFinset
    have hev : ∀ᶠ n in atTop, ∀ d ∈ T,
        ‖PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)‖ * r ^ n ≤ ε := by
      rw [Filter.eventually_all_finset]
      intro d _
      obtain ⟨N, hN⟩ := (coeffTendstoZeroOnClosedDisc_iff hr).1 (coeffTendstoZeroOnClosedDisc_finsuppProd_pow hr hζ d) ε hε
      exact eventually_atTop.2 ⟨N, hN⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hc, hfin⟩ := coeff_subst_eq_finsum_and_support_finite hζ0 F n
    rw [hc]
    refine norm_finsum_mul_le _ hfin (by positivity) hε.le fun d => (hterm d n).trans ?_
    by_cases hd : d.degree ≤ K
    · exact hN n hn d ((Set.Finite.mem_toFinset _).2 hd)
    · push Not at hd
      calc _ ≤ s ^ d.degree := gaussBound_finsuppProd_pow hr hGB d n
        _ ≤ s ^ K := pow_le_pow_of_le_one hs0.le hs.le hd.le
        _ ≤ ε := hK.le
  · intro n hn
    obtain ⟨hc, hfin⟩ := coeff_subst_eq_finsum_and_support_finite hζ0 F n
    rw [hc]
    refine norm_finsum_mul_le _ hfin (by positivity) hs0.le fun d => ?_
    by_cases hd : d = 0
    · subst hd
      rcases hn with hn | h0
      · simp [Finsupp.prod_zero_index, PowerSeries.coeff_one, hn.ne']
        exact hs0.le
      · rw [coeff_zero_eq_constantCoeff_apply, h0]
        simpa using hs0.le
    · refine (hterm d n).trans ?_
      calc _ ≤ s ^ d.degree := gaussBound_finsuppProd_pow hr hGB d n
        _ ≤ s := pow_le_of_le_one hs0.le hs.le fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)

theorem coeffTendstoZeroOnClosedDisc_powerSeries_subst {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {θ ξ : PowerSeries P} (hθ : CoeffsNormLeOne θ)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hξ : CoeffTendstoZeroOnClosedDisc ξ r) :
    CoeffTendstoZeroOnClosedDisc (PowerSeries.subst θ ξ) r ∧ ∀ s : ℝ, 0 ≤ s → (∀ n, ‖PowerSeries.coeff n ξ‖ * r ^ n ≤ s) →
      ∀ n, ‖PowerSeries.coeff n (PowerSeries.subst θ ξ)‖ * r ^ n ≤ s := by
  have ha := PowerSeries.HasSubst.of_constantCoeff_zero' hθ0
  have hθG : GaussBound θ r r := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ0]; simpa using hr
    · calc _ ≤ 1 * r ^ n := mul_le_mul_of_nonneg_right (norm_coeff_le_one_of_coeffsNormLeOne hθ n) (by positivity)
        _ = r ^ n := one_mul _
        _ ≤ r := pow_le_of_le_one hr hr1.le hn.ne'
  have hpow : ∀ k, GaussBound (θ ^ k) r (r ^ k) := gaussBound_pow hr hθG
  have hterm : ∀ k n, ‖PowerSeries.coeff k ξ • PowerSeries.coeff n (θ ^ k)‖ * r ^ n ≤
      ‖PowerSeries.coeff k ξ‖ * r ^ k := fun k n => by
    rw [smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpow k n) (norm_nonneg _)
  have hθd : CoeffTendstoZeroOnClosedDisc θ r := coeffTendstoZeroOnClosedDisc_of_coeffsNormLeOne hθ hr hr1
  refine ⟨?_, fun s hs hξs n => ?_⟩
  · rw [coeffTendstoZeroOnClosedDisc_iff hr] at hξ ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hξ ε hε
    have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K,
        ‖PowerSeries.coeff n (θ ^ k)‖ * r ^ n ≤ ε / (‖PowerSeries.coeff k ξ‖ + 1) := by
      rw [Filter.eventually_all_finset]
      intro k _
      obtain ⟨N, hN⟩ := (coeffTendstoZeroOnClosedDisc_iff hr).1 (coeffTendstoZeroOnClosedDisc_pow hr hθd k)
        (ε / (‖PowerSeries.coeff k ξ‖ + 1)) (by positivity)
      exact eventually_atTop.2 ⟨N, hN⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    rw [PowerSeries.coeff_subst' ha]
    refine norm_finsum_mul_le _ (PowerSeries.coeff_subst_finite' ha ξ n) (by positivity) hε.le
      fun k => ?_
    by_cases hk : K ≤ k
    · exact (hterm k n).trans (hK k hk)
    · push Not at hk
      rw [smul_eq_mul, norm_mul, mul_assoc]
      have h1 := hN n hn k (Finset.mem_range.2 hk)
      calc _ ≤ ‖PowerSeries.coeff k ξ‖ * (ε / (‖PowerSeries.coeff k ξ‖ + 1)) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (PowerSeries.coeff k ξ)]
  · rw [PowerSeries.coeff_subst' ha]
    exact norm_finsum_mul_le _ (PowerSeries.coeff_subst_finite' ha ξ n) (by positivity) hs
      fun k => (hterm k n).trans (hξs k)

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.GaussBound
