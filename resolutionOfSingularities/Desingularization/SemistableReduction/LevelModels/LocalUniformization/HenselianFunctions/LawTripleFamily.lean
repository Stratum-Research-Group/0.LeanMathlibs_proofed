import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LawPolynomial
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem hasSum_lawCoeff_mul_pow {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (c Y X : Ω) (n : ℕ) :
    HasSum (fun ee : ℕ × ℕ => lawCoeff c n ee.1 ee.2 * Y ^ ee.1 * X ^ ee.2) ((Y + X + c * Y * X) ^ n) := by
  classical
  set s := (lawPolynomial c ^ n).support.image (fun d : Fin 2 →₀ ℕ => (d 0, d 1)) with hs
  have hzero : ∀ ee ∉ s, lawCoeff c n ee.1 ee.2 * Y ^ ee.1 * X ^ ee.2 = 0 := by
    intro ee hee
    have : lawCoeff c n ee.1 ee.2 = 0 := by
      rw [lawCoeff_eq_coeff_lawPolynomial_pow]
      by_contra hne
      apply hee
      rw [hs, Finset.mem_image]
      exact ⟨_, MvPolynomial.mem_support_iff.mpr hne, by simp⟩
    simp [this]
  have heq : ∑ ee ∈ s, lawCoeff c n ee.1 ee.2 * Y ^ ee.1 * X ^ ee.2 = (Y + X + c * Y * X) ^ n := by
    rw [hs, Finset.sum_image]
    · rw [← eval₂_lawPolynomial_pow, MvPolynomial.eval₂_eq']
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [lawCoeff_eq_coeff_lawPolynomial_pow, ← eq_single_zero_add_single_one d, Fin.prod_univ_two]
      simp [mul_assoc]
    · intro d₁ _ d₂ _ h
      simp only [Prod.mk.injEq] at h
      rw [eq_single_zero_add_single_one d₁, eq_single_zero_add_single_one d₂, h.1, h.2]
  exact heq ▸ hasSum_sum_of_ne_finset_zero hzero

set_option maxHeartbeats 850000 in
theorem summable_pow_mul_pow_mul_pow {μ : ℝ≥0} (hμ : μ < 1) :
    Summable (fun x : ℕ × (ℕ × ℕ) => (μ : ℝ) ^ x.1 * ((μ : ℝ) ^ x.2.1 * (μ : ℝ) ^ x.2.2)) := by
  have hμ₀ : (0 : ℝ) ≤ μ := μ.2
  have hμ₁ : (μ : ℝ) < 1 := hμ
  have hgeo : Summable (fun n : ℕ => (μ : ℝ) ^ n) := summable_geometric_of_lt_one hμ₀ hμ₁
  have hnonneg (n : ℕ) : 0 ≤ (μ : ℝ) ^ n := pow_nonneg hμ₀ n
  have hsum2 : Summable (fun e : ℕ × ℕ => (μ : ℝ) ^ e.1 * (μ : ℝ) ^ e.2) :=
    hgeo.mul_of_nonneg hgeo hnonneg hnonneg
  exact hgeo.mul_of_nonneg hsum2 hnonneg (fun e => mul_nonneg (hnonneg e.1) (hnonneg e.2))

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem nnnorm_add_add_mul_le (c Y X : Ω) (hc : ‖c‖₊ ≤ 1) {ρ : ℝ≥0} (hρ : ρ < 1) (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) :
    ‖Y + X + c * Y * X‖₊ ≤ ρ := by
  refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le hY hX)
  · rw [nnnorm_mul, nnnorm_mul]
    calc ‖c‖₊ * ‖Y‖₊ * ‖X‖₊ ≤ 1 * ρ * ρ := by gcongr
      _ ≤ ρ := by rw [one_mul]; exact mul_le_of_le_one_right zero_le hρ.le

noncomputable def lawTripleFamily (A : FormalFlow L) (f : L) (c X Y : Ω) (x : ℕ × (ℕ × ℕ)) : Ω :=
  A.coeff x.1 f * (lawCoeff c x.1 x.2.1 x.2.2 * Y ^ x.2.1 * X ^ x.2.2)

theorem nnnorm_lawTripleFamily_le (A : FormalFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) {c X Y : Ω} (hc : ‖c‖₊ ≤ 1) {ρ μ : ℝ≥0}
    (hμ1 : μ < 1) (hμρ : ρ ≤ μ ^ 2) (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) (x : ℕ × (ℕ × ℕ)) :
    ‖lawTripleFamily A f c X Y x‖₊ ≤ μ ^ x.1 * (μ ^ x.2.1 * μ ^ x.2.2) := by
  obtain ⟨n, e₁, e₂⟩ := x
  by_cases hn : n ≤ e₁ + e₂
  · simp only [lawTripleFamily, nnnorm_mul, nnnorm_pow]
    have h1 : ‖A.coeff n f‖₊ ≤ 1 := by simpa using coeffBounded_one_of_mem_axisRing A hf n
    have h2 := nnnorm_lawCoeff_le_one hc n e₁ e₂
    calc ‖A.coeff n f‖₊ * (‖lawCoeff c n e₁ e₂‖₊ * ‖Y‖₊ ^ e₁ * ‖X‖₊ ^ e₂)
        ≤ 1 * (1 * (μ ^ 2) ^ e₁ * (μ ^ 2) ^ e₂) := by
          gcongr
          exacts [hY.trans hμρ, hX.trans hμρ]
      _ = μ ^ (2 * (e₁ + e₂)) := by ring
      _ ≤ μ ^ (n + (e₁ + e₂)) := pow_le_pow_of_le_one zero_le hμ1.le (by omega)
      _ = _ := by ring
  · rw [not_le] at hn
    simp [lawTripleFamily, lawCoeff_eq_zero_of_add_lt c hn]

end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
