import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.GroupLawPolynomial
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization

theorem hasSum_groupLawCoeff_mul_pow {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (c Y X : Ω) (n : ℕ) :
    HasSum (fun ee : ℕ × ℕ => groupLawCoeff c n ee.1 ee.2 * Y ^ ee.1 * X ^ ee.2) ((Y + X + c * Y * X) ^ n) := by
  classical
  set s := (lawPolynomial c ^ n).support.image (fun d : Fin 2 →₀ ℕ => (d 0, d 1)) with hs
  have hzero : ∀ ee ∉ s, groupLawCoeff c n ee.1 ee.2 * Y ^ ee.1 * X ^ ee.2 = 0 := by
    intro ee hee
    have : groupLawCoeff c n ee.1 ee.2 = 0 := by
      rw [groupLawCoeff_eq_coeff_lawPolynomial_pow]
      by_contra hne
      apply hee
      rw [hs, Finset.mem_image]
      exact ⟨_, MvPolynomial.mem_support_iff.mpr hne, by simp⟩
    simp [this]
  have heq : ∑ ee ∈ s, groupLawCoeff c n ee.1 ee.2 * Y ^ ee.1 * X ^ ee.2 = (Y + X + c * Y * X) ^ n := by
    rw [hs, Finset.sum_image]
    · rw [← eval₂_lawPolynomial_pow, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [groupLawCoeff_eq_coeff_lawPolynomial_pow, ← eq_single_zero_add_single_one d, Fin.prod_univ_two]
      simp [mul_assoc]
    · intro d₁ _ d₂ _ h
      simp only [Prod.mk.injEq] at h
      rw [eq_single_zero_add_single_one d₁, eq_single_zero_add_single_one d₂, h.1, h.2]
  exact heq ▸ hasSum_sum_of_ne_finset_zero hzero

set_option maxHeartbeats 600000 in
theorem summable_geometric_triple {μ : ℝ≥0} (hμ : μ < 1) :
    Summable (fun x : ℕ × (ℕ × ℕ) => (μ : ℝ) ^ x.1 * ((μ : ℝ) ^ x.2.1 * (μ : ℝ) ^ x.2.2)) := by
  have hgeo : Summable (fun n : ℕ => ‖((μ : ℝ) ^ n)‖) := by
    simpa using summable_geometric_of_lt_one μ.2 (by exact_mod_cast hμ)
  have hsum2 : Summable (fun ee : ℕ × ℕ => ‖((μ : ℝ) ^ ee.1 * (μ : ℝ) ^ ee.2)‖) := by
    have := summable_mul_of_summable_norm hgeo hgeo
    refine this.norm.congr fun ee => ?_
    simp
  exact summable_mul_of_summable_norm hgeo hsum2

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem nnnorm_add_add_mul_le (c Y X : Ω) (hc : ‖c‖₊ ≤ 1) {ρ : ℝ≥0} (hρ : ρ < 1) (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) :
    ‖Y + X + c * Y * X‖₊ ≤ ρ := by
  refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le hY hX)
  · rw [nnnorm_mul, nnnorm_mul]
    calc ‖c‖₊ * ‖Y‖₊ * ‖X‖₊ ≤ 1 * ρ * ρ := by gcongr
      _ ≤ ρ := by rw [one_mul]; exact mul_le_of_le_one_right zero_le hρ.le

noncomputable def lawTripleTerm (A : PowerSeriesFlow L) (f : L) (c X Y : Ω) (x : ℕ × (ℕ × ℕ)) : Ω :=
  A.coeff x.1 f * (groupLawCoeff c x.1 x.2.1 x.2.2 * Y ^ x.2.1 * X ^ x.2.2)

theorem nnnorm_lawTripleTerm_le (A : PowerSeriesFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) {c X Y : Ω} (hc : ‖c‖₊ ≤ 1) {ρ μ : ℝ≥0}
    (hμ1 : μ < 1) (hμρ : ρ ≤ μ ^ 2) (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) (x : ℕ × (ℕ × ℕ)) :
    ‖lawTripleTerm A f c X Y x‖₊ ≤ μ ^ x.1 * (μ ^ x.2.1 * μ ^ x.2.2) := by
  obtain ⟨n, e₁, e₂⟩ := x
  by_cases hn : n ≤ e₁ + e₂
  · simp only [lawTripleTerm, nnnorm_mul, nnnorm_pow]
    have h1 : ‖A.coeff n f‖₊ ≤ 1 := by simpa using coeffBounded_of_mem_axisRing A hf n
    have h2 := nnnorm_groupLawCoeff_le_one hc n e₁ e₂
    calc ‖A.coeff n f‖₊ * (‖groupLawCoeff c n e₁ e₂‖₊ * ‖Y‖₊ ^ e₁ * ‖X‖₊ ^ e₂)
        ≤ 1 * (1 * (μ ^ 2) ^ e₁ * (μ ^ 2) ^ e₂) := by
          gcongr
          exacts [hY.trans hμρ, hX.trans hμρ]
      _ = μ ^ (2 * (e₁ + e₂)) := by ring
      _ ≤ μ ^ (n + (e₁ + e₂)) := pow_le_pow_of_le_one zero_le hμ1.le (by omega)
      _ = _ := by ring
  · rw [not_le] at hn
    simp [lawTripleTerm, groupLawCoeff_eq_zero_of_add_lt c hn]

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
