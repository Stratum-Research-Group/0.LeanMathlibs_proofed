import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedLeadingTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries Filter Topology
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

noncomputable def scaledPolydiscWeight (ρ : σ → ℝ) (r : ℝ) (d : σ →₀ ℕ) : ℝ := radiusPow ρ d * r ^ Finsupp.degree d

lemma isMultiplicativeWeight_scaledPolydiscWeight {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {r : ℝ} (hr : 0 ≤ r) : IsMultiplicativeWeight (scaledPolydiscWeight ρ r) :=
  isMultiplicativeWeight_mul_pow_degree (isMultiplicativeWeight_radiusPow hρ) hr

lemma toFun_coeff_mul_scaledPolydiscWeight_le_mul_pow (w : SeminormPoint vk K) {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t r : ℝ} (hr : 0 ≤ r) (h : IsBoundedOnPolydisc w ρ F t)
    (d : σ →₀ ℕ) : w.v (coeff d F) * scaledPolydiscWeight ρ r d ≤ t * r ^ Finsupp.degree d := by
  unfold scaledPolydiscWeight
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.2 d) (pow_nonneg hr _)

lemma toFun_coeff_mul_scaledPolydiscWeight_le (w : SeminormPoint vk K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ K} {t r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (h : IsBoundedOnPolydisc w ρ F t) (d : σ →₀ ℕ) : w.v (coeff d F) * scaledPolydiscWeight ρ r d ≤ t := by
  unfold scaledPolydiscWeight
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (w.nonneg _) ((isMultiplicativeWeight_radiusPow hρ).2.1 d))
    (pow_le_one₀ hr0 hr1)).trans (h.2 d)

lemma setOf_le_finite_of_le_mul_pow_degree [Finite σ] {a : (σ →₀ ℕ) → ℝ} {B s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (h : ∀ d, a d ≤ B * s ^ Finsupp.degree d) : ∀ c, 0 < c → {d | c ≤ a d}.Finite := by
  intro c hc
  by_cases hB : B ≤ 0
  · apply Set.Finite.subset Set.finite_empty
    intro d hd
    have h1 := h d
    have h2 : B * s ^ Finsupp.degree d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB (pow_nonneg hs0 _)
    exact absurd (le_trans (le_trans (le_of_eq rfl) hd) (h1.trans h2)) (not_le.mpr hc)
  · push Not at hB
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hc hB) hs1
    apply (Finsupp.finite_of_degree_lt (σ := σ) N).subset
    intro d hd
    simp only [Set.mem_ofPred_eq] at hd ⊢
    by_contra hc'
    push Not at hc'
    have h3 : s ^ Finsupp.degree d ≤ s ^ N := pow_le_pow_of_le_one hs0 hs1.le hc'
    have h4 : B * s ^ Finsupp.degree d < c := by
      calc B * s ^ Finsupp.degree d ≤ B * s ^ N := mul_le_mul_of_nonneg_left h3 hB.le
        _ < B * (c / B) := mul_lt_mul_of_pos_left hN hB
        _ = c := by field_simp
    linarith [h d]

lemma exists_isWeightedLeadingTerm (w : SeminormPoint vk K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ)
    (F : MvPowerSeries σ K) (hfin : ∀ c, 0 < c → {d | c ≤ w.v (coeff d F) * W d}.Finite)
    (d₁ : σ →₀ ℕ) (h₁ : 0 < w.v (coeff d₁ F) * W d₁) : ∃ A d₀, 0 < A ∧ IsWeightedLeadingTerm w W m F A d₀ := by
  classical
  set a : (σ →₀ ℕ) → ℝ := fun d => w.v (coeff d F) * W d with ha
  have hD := hfin _ h₁
  set D := hD.toFinset
  have hd₁ : d₁ ∈ D := by simp [D]
  obtain ⟨d₂, hd₂, hmax⟩ := D.exists_max_image a ⟨d₁, hd₁⟩
  have hA : 0 < a d₂ := lt_of_lt_of_le h₁ (hmax d₁ hd₁)
  have hall : ∀ d, a d ≤ a d₂ := by
    intro d
    by_cases hd : a d₁ ≤ a d
    · exact hmax d (by simpa [D, ha] using hd)
    · exact (le_of_lt (not_le.mp hd)).trans (hmax d₁ hd₁)
  set Mx := D.filter (fun d => a d = a d₂)
  have hd₂' : d₂ ∈ Mx := by simp [Mx, hd₂]
  obtain ⟨d₀, hd₀, hmax'⟩ := Mx.exists_max_image m.toSyn ⟨d₂, hd₂'⟩
  refine ⟨a d₂, d₀, hA, hall, (Finset.mem_filter.mp hd₀).2, fun d hd => ?_⟩
  rcases lt_or_eq_of_le (hall d) with h | h
  · exact h
  · exfalso
    have hdD : d ∈ D := by
      simp only [D, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (hmax d₁ hd₁).trans (le_of_eq h.symm)
    have := hmax' d (Finset.mem_filter.mpr ⟨hdD, h⟩)
    exact absurd hd (not_lt.mpr this)

lemma le_of_forall_mul_pow_le {X t : ℝ} (n : ℕ) (h : ∀ s : ℝ, 0 ≤ s → s < 1 → X * s ^ n ≤ t) : X ≤ t := by
  have ht : Tendsto (fun s : ℝ => X * s ^ n) (𝓝[<] 1) (𝓝 (X * 1 ^ n)) :=
    ((continuous_const.mul (continuous_pow n)).tendsto 1).mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ s in 𝓝[<] (1 : ℝ), X * s ^ n ≤ t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
      (fun s hs => h s hs.1.le hs.2)
  have := le_of_tendsto ht ev
  simpa using this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
