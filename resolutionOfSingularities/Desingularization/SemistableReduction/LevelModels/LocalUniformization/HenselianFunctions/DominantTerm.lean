import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartSubringCloseness
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem hasSum_eval_zero {e : ℕ} (c : (Fin e →₀ ℕ) → Ω) :
    HasSum (fun d => c d * ∏ i, (0 : Fin e → Ω) i ^ d i) (c 0) := by
  have : (fun d => c d * ∏ i, (0 : Fin e → Ω) i ^ d i) = fun d => if d = 0 then c 0 else 0 := by
    funext d
    split_ifs with hd
    · subst hd; simp
    · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hd (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]
  rw [this]
  exact hasSum_ite_eq 0 (c 0)

theorem isClose_act_zero_of_dominant_constant_coeff (D : PushedEmbeddingData X L) (hdom : ∀ b : chartSubring X.C₃, ∃ c : (Fin X.e →₀ ℕ) → Ω,
      (∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, s i ^ d i) (X.T₄ (evalPoint (restrictPoint K.val (chartSubring X.C₄)) s) b)) ∧
      ∀ d, ‖c d‖ * (fourthScaleRadius D : ℝ) ^ d.degree ≤ ‖c 0‖)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖ ≤ 1) : IsClose (X.Θ.act K.val 0) (X.Θ.act K.val s) := by
  have hru0 : (0 : ℝ) < D.Y.ru := by exact_mod_cast D.Y.ru_pos
  have hru1 : (D.Y.ru : ℝ) < 1 := by exact_mod_cast D.Y.ru_lt
  refine ⟨D.Y.ru, hru1, norm_sub_le_mul_of_forall_chartSubring X.C₃ _ _ hru0.le hru1 fun b => ?_⟩
  obtain ⟨c, hc, hd⟩ := hdom b
  have hν : ‖((X.ν₄ : K) : Ω)‖ = (fourthScaleRadius D : ℝ) * D.Y.ru := by
    simp only [fourthScaleRadius, NNReal.coe_mul, NNReal.coe_inv, coe_nnnorm]; field_simp
  have hνs : ∀ i, ‖((X.ν₄ : K) : Ω) * s i‖ ≤ 1 := fun i => by
    rw [norm_mul]
    have := nnnorm_fourthScale_lt_radius D
    have h1 : ‖((X.ν₄ : K) : Ω)‖ ≤ 1 := by
      have : ‖((X.ν₄ : K) : Ω)‖ < D.Y.ru := by exact_mod_cast this
      linarith
    nlinarith [hs i, norm_nonneg ((X.ν₄ : K) : Ω), norm_nonneg (s i)]
  have hact : X.T₄ (evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) =
      restrictPoint (X.Θ.act K.val s) (chartSubring X.C₃) := X.h₄.act K.val s (fun f => rfl) hs
  have h1 := hc _ hνs
  rw [hact] at h1
  have h0 := hasSum_eval_zero c
  have h0' := hc 0 (by simp)
  rw [fourthExtension_evalPoint_zero] at h0'
  have e0 : X.Θ.act K.val 0 (b : K) = c 0 := h0'.unique h0
  have hsub := h1.sub h0
  change ‖X.Θ.act K.val s (b : K) - X.Θ.act K.val 0 (b : K)‖ ≤ _
  rw [show X.Θ.act K.val s (b : K) = restrictPoint (X.Θ.act K.val s) (chartSubring X.C₃) b from rfl, e0, ← hsub.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun d => ?_
  by_cases hd0 : d = 0
  · subst hd0; simp; positivity
  · simp only [show ∏ i, (0 : Fin X.e → Ω) i ^ d i = 0 from by
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hd0 (Finsupp.ext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero, sub_zero]
    have hdeg : 1 ≤ d.degree := by
      by_contra h
      push Not at h
      exact hd0 ((Finsupp.degree_eq_zero_iff d).1 (by omega))
    rw [norm_mul, norm_prod]
    have hp : ∏ i, ‖(((X.ν₄ : K) : Ω) * s i) ^ d i‖ ≤ ((fourthScaleRadius D : ℝ) * D.Y.ru) ^ d.degree := by
      rw [← prod_pow_eq_pow_degree]
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
      rw [norm_pow, ← hν]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hs i)
    calc ‖c d‖ * ∏ i, ‖(((X.ν₄ : K) : Ω) * s i) ^ d i‖ ≤ ‖c d‖ * ((fourthScaleRadius D : ℝ) * D.Y.ru) ^ d.degree :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (‖c d‖ * (fourthScaleRadius D : ℝ) ^ d.degree) * (D.Y.ru : ℝ) ^ d.degree := by ring
      _ ≤ ‖c 0‖ * (D.Y.ru : ℝ) ^ 1 :=
          mul_le_mul (hd d) (pow_le_pow_of_le_one hru0.le hru1.le hdeg) (by positivity) (norm_nonneg _)
      _ = D.Y.ru * ‖c 0‖ := by ring

theorem exists_hasSum_baseEmbedding_dominant_term [CompleteSpace Ω] (hT : HenselianIsRestrictedPowerSeries.{u}) (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) :
    ∃ b : chartSubring X.C₃, ∃ c : (Fin X.e →₀ ℕ) → Ω, (∀ d, ‖c d‖ ≤ 1) ∧ Tendsto c cofinite (𝓝 0) ∧
      (∀ d, c d ∈ closure (K : Set Ω)) ∧
      HasSum (fun d => c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) (D.Q₀ (b : K)) ∧
      ∃ d₀, d₀ ≠ 0 ∧ c d₀ ≠ 0 ∧ ‖D.Q₀ (b : K)‖ = ‖c d₀‖ * (fourthScaleRadius D : ℝ) ^ d₀.degree ∧
        ∀ d, ‖c d‖ * (fourthScaleRadius D : ℝ) ^ d.degree ≤ ‖c d₀‖ * (fourthScaleRadius D : ℝ) ^ d₀.degree := by
  by_contra H
  have hdom : ∀ b : chartSubring X.C₃, ∃ c : (Fin X.e →₀ ℕ) → Ω,
      (∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, s i ^ d i) (X.T₄ (evalPoint (restrictPoint K.val (chartSubring X.C₄)) s) b)) ∧
      ∀ d, ‖c d‖ * (fourthScaleRadius D : ℝ) ^ d.degree ≤ ‖c 0‖ := by
    intro b
    obtain ⟨c, hc1, hc2, hc3, hc4, hs, d₀, h1, h2⟩ := exists_hasSum_baseEmbedding_norm_eq_max hT hG hL D b
    refine ⟨c, hc4, fun d => ?_⟩
    by_cases hd : d₀ = 0
    · subst hd; simpa using h2 d
    · by_cases hc : c d₀ = 0
      · have := h2 d; rw [hc, norm_zero, zero_mul] at this; exact this.trans (norm_nonneg _)
      · exact absurd ⟨b, c, hc1, hc2, hc3, hs, d₀, hd, hc, h1, h2⟩ H
  obtain ⟨s, hs1, hs2⟩ := X.notNull
  exact hs2 (isClose_trans (X.zero K.val (fun f => rfl)) (isClose_act_zero_of_dominant_constant_coeff D hdom s hs1))

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
