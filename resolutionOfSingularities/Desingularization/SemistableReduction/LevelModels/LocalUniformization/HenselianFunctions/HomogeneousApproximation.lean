import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ShiftParams
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem prod_mul_pow_eq_pow_degree_mul_prod {e : ℕ} (x : Ω) (t : Fin e → Ω) (d : Fin e →₀ ℕ) :
    ∏ i, (x * t i) ^ d i = x ^ d.degree * ∏ i, t i ^ d i := by
  rw [Finset.prod_congr rfl fun i _ => mul_pow x (t i) (d i), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]

theorem exists_isHomogeneous_near_baseEmbedding_mul_pow [CompleteSpace Ω] (hT : HenselianIsRestrictedPowerSeries.{u}) (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) :
    ∃ (b : chartSubring X.C₃) (γ : Ω) (m₀ : ℕ) (H : MvPolynomial (Fin X.e) Ω),
      0 < m₀ ∧ γ ≠ 0 ∧ γ ∈ closureSubfield K ∧ (∃ h ∈ K, ‖h‖ = ‖γ‖) ∧ H.IsHomogeneous m₀ ∧ CoeffsMemClosure K H ∧
      ‖eval D.Y.s' H‖ = 1 ∧ ‖D.Q₀ (b : K) * D.Y.u ^ m₀ / γ‖ = 1 ∧
      ‖D.Q₀ (b : K) * D.Y.u ^ m₀ / γ - eval D.Y.s' H‖ < 1 := by
  classical
  obtain ⟨b, c, hc1, hc2, hc3, hs, d₀, hd₀, hcd₀, hM, hdom⟩ := exists_hasSum_baseEmbedding_dominant_term hT hG hL D
  have hr0 : (0 : ℝ) < fourthScaleRadius D := by exact_mod_cast fourthScaleRadius_pos D
  have hr1 : (fourthScaleRadius D : ℝ) ≤ 1 := by exact_mod_cast radius_le_one D
  have hm₀ : 0 < d₀.degree := Nat.pos_of_ne_zero fun h => hd₀ ((Finsupp.degree_eq_zero_iff d₀).1 h)
  have hMpos : 0 < ‖c d₀‖ * (fourthScaleRadius D : ℝ) ^ d₀.degree := mul_pos (norm_pos_iff.2 hcd₀) (pow_pos hr0 _)
  have hSfin : {d | ‖c d‖ * (fourthScaleRadius D : ℝ) ^ d.degree = ‖c d₀‖ * (fourthScaleRadius D : ℝ) ^ d₀.degree}.Finite := by
    have h1 := Filter.eventually_cofinite.1 (hc2 (Metric.ball_mem_nhds 0 hMpos))
    refine h1.subset fun d hd => ?_
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, not_lt]
    have : ‖c d‖ * (fourthScaleRadius D : ℝ) ^ d.degree ≤ ‖c d‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0.le hr1)
    rw [← hd]; exact this
  set Sf := hSfin.toFinset with hSfdef
  have hmemS : ∀ d, d ∈ Sf ↔ ‖c d‖ * (fourthScaleRadius D : ℝ) ^ d.degree = ‖c d₀‖ * (fourthScaleRadius D : ℝ) ^ d₀.degree :=
    fun d => Set.Finite.mem_toFinset _
  have hcne : ∀ d ∈ Sf, c d ≠ 0 := fun d hd h0 => by
    rw [hmemS, h0, norm_zero, zero_mul] at hd; exact hMpos.ne hd
  have hdegS : ∀ d ∈ Sf, d.degree = d₀.degree := fun d hd =>
    eq_of_norm_mul_radius_pow_eq D (hc3 d) (hc3 d₀) (hcne d hd) hcd₀ ((hmemS d).1 hd)
  have hnormS : ∀ d ∈ Sf, ‖c d‖ = ‖c d₀‖ := fun d hd => by
    have h := (hmemS d).1 hd; rw [hdegS d hd] at h
    exact mul_right_cancel₀ (pow_pos hr0 _).ne' h
  have hd₀S : d₀ ∈ Sf := (hmemS d₀).2 rfl
  have hν0 : ((X.ν₄ : K) : Ω) ≠ 0 := fourthScale_ne_zero X
  have hνS : ((X.ν₄ : K) : Ω) ∈ closureSubfield K := mem_closureSubfield_of_mem (X.ν₄ : K).2
  have hγ0 : c d₀ * ((X.ν₄ : K) : Ω) ^ d₀.degree ≠ 0 := mul_ne_zero hcd₀ (pow_ne_zero _ hν0)
  have hγS : c d₀ * ((X.ν₄ : K) : Ω) ^ d₀.degree ∈ closureSubfield K := mul_mem (hc3 d₀) (pow_mem hνS _)
  set γ : Ω := c d₀ * ((X.ν₄ : K) : Ω) ^ d₀.degree with hγdef
  have hγK : ∃ h ∈ K, ‖h‖ = ‖γ‖ := by
    obtain ⟨g, hgK, hg⟩ := exists_mem_norm_eq_of_mem_closure (hc3 d₀) hcd₀
    exact ⟨g * ((X.ν₄ : K) : Ω) ^ d₀.degree, mul_mem hgK (pow_mem (X.ν₄ : K).2 _),
      by rw [norm_mul, norm_mul, hg]⟩
  let e : (Fin X.e →₀ ℕ) → Ω := fun d => c d * ((X.ν₄ : K) : Ω) ^ d₀.degree / γ
  let H : MvPolynomial (Fin X.e) Ω := ∑ d ∈ Sf, monomial d (e d)
  have hHc : ∀ d, H.coeff d = if d ∈ Sf then e d else 0 := fun d => by
    simp only [H, coeff_sum, coeff_monomial]; rw [Finset.sum_ite_eq' Sf d]
  have heS : ∀ d ∈ Sf, ‖e d‖ = 1 := fun d hd => by
    simp only [e, hγdef, norm_div, norm_mul, norm_pow, hnormS d hd]
    exact div_self (by rw [← norm_pow, ← norm_mul]; exact norm_ne_zero_iff.2 hγ0)
  have he0 : e d₀ = 1 := div_self hγ0
  have hHhom : H.IsHomogeneous d₀.degree :=
    IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (hdegS d hd)
  have hHS : CoeffsMemClosure K H := CoeffsMemClosure.sum _ fun d _ => CoeffsMemClosure.monomial (div_mem (mul_mem (hc3 d) (pow_mem hνS _)) hγS) d
  have hs'G : IsGaussOver (K.toSubfield : Set Ω) D.Y.s' 1 := by simpa using isGaussOver_of_isGaussTuple (isGaussTuple_shiftParams D)
  have hs1 : ∀ i, ‖D.Y.s' i‖ ≤ 1 := fun i => (norm_shiftParams D i).le
  have hHn : ‖eval D.Y.s' H‖ = 1 := by
    apply le_antisymm
    · by_cases hH0 : H = 0
      · rw [hH0, map_zero, norm_zero]; exact zero_le_one
      · obtain ⟨d, -, hle⟩ := exists_mem_support_norm_eval_le_norm_coeff hs1 H hH0
        rw [hHc] at hle
        split_ifs at hle with h
        · exact hle.trans (heS d h).le
        · exact hle.trans (by rw [norm_zero]; exact zero_le_one)
    · have := norm_coeff_le_norm_eval_of_isGaussOver hG hs'G hs1 H hHS d₀
      rwa [hHc, if_pos hd₀S, he0, norm_one] at this
  have hun : ‖D.Y.u‖ = D.Y.ru := norm_gaussVariable D
  have hru : (0 : ℝ) < D.Y.ru := by exact_mod_cast D.Y.ru_pos
  have hMγ : ‖c d₀‖ * (fourthScaleRadius D : ℝ) ^ d₀.degree * (D.Y.ru : ℝ) ^ d₀.degree = ‖γ‖ := by
    rw [hγdef, norm_mul, norm_pow, mul_assoc, ← mul_pow]
    congr 2
    simp only [fourthScaleRadius, NNReal.coe_mul, NNReal.coe_inv, coe_nnnorm]
    field_simp
  have hγn : 0 < ‖γ‖ := norm_pos_iff.2 hγ0
  have hy : ‖D.Q₀ (b : K) * D.Y.u ^ d₀.degree / γ‖ = 1 := by
    rw [norm_div, norm_mul, norm_pow, hM, hun, hMγ, div_self hγn.ne']
  let g : (Fin X.e →₀ ℕ) → Ω := fun d => if d ∈ Sf then 0 else c d
  have hfin0 : HasSum (fun d => if d ∈ Sf then c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i else 0)
      (∑ d ∈ Sf, if d ∈ Sf then c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i else 0) :=
    hasSum_sum_of_ne_finset_zero (fun d hd => if_neg hd)
  have hfin : HasSum (fun d => if d ∈ Sf then c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i else 0)
      (∑ d ∈ Sf, c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) := by
    rwa [Finset.sum_congr rfl fun d hd => if_pos hd] at hfin0
  have hT := hs.sub hfin
  have hgf : (fun d => c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i -
      if d ∈ Sf then c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i else 0) =
      fun d => g d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i := by
    funext d; simp only [g]; split_ifs <;> ring
  rw [hgf] at hT
  have hσn : ∀ i, ‖((X.ν₄ : K) : Ω) * D.τ i‖ = fourthScaleRadius D := (norm_le_norm_eval₂_of_isGaussTuple (isGaussTuple_fourthScale_mul_scaledPoint D)).1
  have hgt : Tendsto g cofinite (𝓝 0) := by
    refine squeeze_zero_norm (fun d => ?_) (by simpa using hc2.norm)
    simp only [g]; split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  have hgc : ∀ d, g d ∈ closure (K.toSubfield : Set Ω) := fun d => by
    simp only [g]; split_ifs
    · exact subset_closure K.zero_mem
    · exact hc3 d
  obtain ⟨d₁, h1, -⟩ := hG Ω K.toSubfield X.e _ (fourthScaleRadius D) hr0 hr1 (isGaussOver_of_isGaussTuple (isGaussTuple_fourthScale_mul_scaledPoint D))
    (fun i => (hσn i).le) g hgt hgc
  rw [hT.tsum_eq] at h1
  have hTlt : ‖D.Q₀ (b : K) - ∑ d ∈ Sf, c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i‖ <
      ‖c d₀‖ * (fourthScaleRadius D : ℝ) ^ d₀.degree := by
    rw [h1]
    by_cases hd1 : d₁ ∈ Sf
    · simp only [g, if_pos hd1, norm_zero, zero_mul]; exact hMpos
    · simp only [g, if_neg hd1]
      exact lt_of_le_of_ne (hdom d₁) (fun h => hd1 ((hmemS d₁).2 h))
  have hsum : eval D.Y.s' H = ∑ d ∈ Sf, c d * (∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) * D.Y.u ^ d₀.degree / γ := by
    simp only [H, map_sum, eval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hs' : ∀ i, D.Y.s' i = D.Y.u * D.τ i := D.hs'
    simp only [hs']
    rw [prod_mul_pow_eq_pow_degree_mul_prod, prod_mul_pow_eq_pow_degree_mul_prod, hdegS d hd]
    simp only [e]
    field_simp
  have hyy : D.Q₀ (b : K) * D.Y.u ^ d₀.degree / γ - eval D.Y.s' H =
      (D.Q₀ (b : K) - ∑ d ∈ Sf, c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) * D.Y.u ^ d₀.degree / γ := by
    rw [hsum, sub_mul, sub_div, Finset.sum_mul, Finset.sum_div]
  refine ⟨b, γ, d₀.degree, H, hm₀, hγ0, hγS, hγK, hHhom, hHS, hHn, hy, ?_⟩
  rw [hyy, norm_div, norm_mul, norm_pow, hun, div_lt_one hγn, ← hMγ]
  exact mul_lt_mul_of_pos_right hTlt (pow_pos hru _)

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
