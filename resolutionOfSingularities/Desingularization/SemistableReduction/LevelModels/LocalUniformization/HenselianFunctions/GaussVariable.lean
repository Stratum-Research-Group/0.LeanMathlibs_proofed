import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddingRadius
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem isGaussTuple_gaussVariable_fieldRange (D : PushedEmbeddingData X L) : IsGaussTuple (normValuation Ω) D.Q₀.fieldRange.val ![D.Y.u] ![D.Y.ru] :=
  isGaussTuple_of_le le_sup_right D.hu

theorem norm_gaussVariable (D : PushedEmbeddingData X L) : ‖D.Y.u‖ = D.Y.ru := by
  have := (norm_le_norm_eval₂_of_isGaussTuple (isGaussTuple_gaussVariable_fieldRange D)).1 0
  simpa using this

theorem gaussVariable_ne_zero (D : PushedEmbeddingData X L) : D.Y.u ≠ 0 := fun h => by
  have := norm_gaussVariable D
  rw [h, norm_zero] at this
  exact D.Y.ru_pos.ne' (by exact_mod_cast this.symm)

theorem eval₂_baseEmbedding_eq_eval₂_fieldRange (D : PushedEmbeddingData X L) (q : MvPolynomial (Fin 1) K) :
    eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q =
      eval₂ (D.Q₀.fieldRange.val : D.Q₀.fieldRange →+* Ω) ![D.Y.u] (map (fieldRangeRestrict D.Q₀ : K →+* D.Q₀.fieldRange) q) := by
  rw [eval₂_map]
  rfl

theorem exists_norm_eval₂_baseEmbedding_eq (D : PushedEmbeddingData X L) (q : MvPolynomial (Fin 1) K) (hq : q ≠ 0) :
    ∃ d ∈ q.support, ‖eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q‖ = ‖D.Q₀ (q.coeff d)‖ * (D.Y.ru : ℝ) ^ (d 0) := by
  classical
  obtain ⟨d, hd, hmax⟩ := q.support.exists_max_image (fun d => ‖D.Q₀ (q.coeff d)‖ * (D.Y.ru : ℝ) ^ (d 0))
    (support_nonempty.2 hq)
  refine ⟨d, hd, le_antisymm ?_ ?_⟩
  · rw [eval₂_eq_sum_support D.Q₀]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d' hd' => ?_
    refine le_trans (le_of_eq ?_) (hmax d' hd')
    simp [norm_mul, norm_gaussVariable D]
  · have h := (norm_le_norm_eval₂_of_isGaussTuple (isGaussTuple_gaussVariable_fieldRange D)).2 (map (fieldRangeRestrict D.Q₀ : K →+* D.Q₀.fieldRange) q) d
    rw [← eval₂_baseEmbedding_eq_eval₂_fieldRange, coeff_map] at h
    refine le_trans (le_of_eq ?_) h
    simp [norm_gaussVariable D, fieldRangeRestrict_apply]

theorem embedding_evalTupleHom (D : PushedEmbeddingData X L) (q : MvPolynomial (Fin 1) K) :
    D.Y.Q (evalTupleHom le_sup_left (mem_adjoinParams K ![D.Y.u]) q) = eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q := by
  rw [apply_evalTupleHom]
  have h1 : D.Y.Q.comp (IntermediateField.inclusion le_sup_left) = D.Q₀ := AlgHom.ext D.pushedEmbedding_restrict_eq
  have h2 : (fun i => D.Y.Q ⟨(![D.Y.u] : Fin 1 → Ω) i, mem_adjoinParams K ![D.Y.u] i⟩) = ![D.Y.u] := by
    funext i
    fin_cases i
    exact D.Y.Q_u _ rfl
  rw [h1, h2]

theorem exists_norm_baseEmbedding_chartSubring_eq [CompleteSpace Ω] (hT : HenselianIsRestrictedPowerSeries.{u}) (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L)
    (b : chartSubring X.C₃) (hb : (b : K) ≠ 0) :
    ∃ h ∈ K, h ≠ 0 ∧ ∃ m : ℤ, ‖D.Q₀ (b : K)‖ = ‖h‖ * (D.Y.ru : ℝ) ^ m := by
  obtain ⟨c, -, -, hc3, -, -, d₀, h1, -⟩ := exists_hasSum_baseEmbedding_norm_eq_max hT hG hL D b
  have hQ0 : D.Q₀ (b : K) ≠ 0 := (map_ne_zero _).2 hb
  have hc0 : c d₀ ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_mul] at h1
    exact hQ0 (norm_eq_zero.1 h1)
  obtain ⟨h', hh'K, hh'⟩ := exists_mem_norm_eq_of_mem_closure (hc3 d₀) hc0
  have hν0 := fourthScale_ne_zero X
  have hh'0 : h' ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hh'
    exact hc0 (norm_eq_zero.1 hh'.symm)
  refine ⟨h' * ((X.ν₄ : K) : Ω) ^ d₀.degree, mul_mem hh'K (pow_mem (X.ν₄ : K).2 _),
    mul_ne_zero hh'0 (pow_ne_zero _ hν0), -(d₀.degree : ℤ), ?_⟩
  rw [h1, ← hh', fourthScaleRadius, NNReal.coe_mul, NNReal.coe_inv, coe_nnnorm, mul_pow, norm_mul, norm_pow, zpow_neg,
    zpow_natCast, inv_pow]
  ring

theorem exists_norm_baseEmbedding_eq_mul_radius_zpow [CompleteSpace Ω] (hT : HenselianIsRestrictedPowerSeries.{u}) (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L)
    (x : K) (hx : x ≠ 0) :
    ∃ h ∈ K, h ≠ 0 ∧ ∃ m : ℤ, ‖D.Q₀ x‖ = ‖h‖ * (D.Y.ru : ℝ) ^ m := by
  have := isFractionRing_chartSubring X.C₃
  obtain ⟨b₁, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := chartSubring X.C₃) x
  have hb₂0 : (b₂ : K) ≠ 0 := fun h0 => by
    have : b₂ = 0 := Subtype.ext h0
    exact nonZeroDivisors.ne_zero hb₂ this
  have hb₁0 : (b₁ : K) ≠ 0 := fun h0 => hx (by
    show algebraMap (chartSubring X.C₃) K b₁ / algebraMap (chartSubring X.C₃) K b₂ = 0
    rw [show algebraMap (chartSubring X.C₃) K b₁ = (b₁ : K) from rfl, h0, zero_div])
  obtain ⟨h₁, hh₁, hh₁0, m₁, e₁⟩ := exists_norm_baseEmbedding_chartSubring_eq hT hG hL D b₁ hb₁0
  obtain ⟨h₂, hh₂, hh₂0, m₂, e₂⟩ := exists_norm_baseEmbedding_chartSubring_eq hT hG hL D b₂ hb₂0
  have hru : (D.Y.ru : ℝ) ≠ 0 := by exact_mod_cast D.Y.ru_pos.ne'
  refine ⟨h₁ / h₂, div_mem hh₁ hh₂, div_ne_zero hh₁0 hh₂0, m₁ - m₂, ?_⟩
  rw [map_div₀, norm_div, show algebraMap (chartSubring X.C₃) K b₁ = (b₁ : K) from rfl,
    show algebraMap (chartSubring X.C₃) K b₂ = (b₂ : K) from rfl, e₁, e₂, norm_div, zpow_sub₀ hru]
  have : ‖h₂‖ ≠ 0 := norm_ne_zero_iff.2 hh₂0
  field_simp

theorem exists_norm_embedding_eq_mul_radius_zpow [CompleteSpace Ω] (hT : HenselianIsRestrictedPowerSeries.{u}) (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L)
    (f : adjoinParams K ![D.Y.u]) (hf : D.Y.Q f ≠ 0) :
    ∃ h ∈ K, h ≠ 0 ∧ ∃ m : ℤ, ‖D.Y.Q f‖ = ‖h‖ * (D.Y.ru : ℝ) ^ m := by
  obtain ⟨q₁, q₂, rfl⟩ := exists_eq_evalTupleHom_div le_sup_left (mem_adjoinParams K ![D.Y.u]) le_rfl f
  rw [map_div₀, embedding_evalTupleHom, embedding_evalTupleHom] at hf ⊢
  have hn : eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q₁ ≠ 0 := fun h0 => hf (by rw [h0, zero_div])
  have hd : eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q₂ ≠ 0 := fun h0 => hf (by rw [h0, div_zero])
  have hq₁ : q₁ ≠ 0 := fun h0 => hn (by rw [h0, eval₂_zero])
  have hq₂ : q₂ ≠ 0 := fun h0 => hd (by rw [h0, eval₂_zero])
  obtain ⟨d₁, hd₁, e₁⟩ := exists_norm_eval₂_baseEmbedding_eq D q₁ hq₁
  obtain ⟨d₂, hd₂, e₂⟩ := exists_norm_eval₂_baseEmbedding_eq D q₂ hq₂
  obtain ⟨h₁, hh₁, hh₁0, m₁, f₁⟩ := exists_norm_baseEmbedding_eq_mul_radius_zpow hT hG hL D _ (mem_support_iff.1 hd₁)
  obtain ⟨h₂, hh₂, hh₂0, m₂, f₂⟩ := exists_norm_baseEmbedding_eq_mul_radius_zpow hT hG hL D _ (mem_support_iff.1 hd₂)
  have hru : (D.Y.ru : ℝ) ≠ 0 := by exact_mod_cast D.Y.ru_pos.ne'
  refine ⟨h₁ / h₂, div_mem hh₁ hh₂, div_ne_zero hh₁0 hh₂0, (m₁ + d₁ 0) - (m₂ + d₂ 0), ?_⟩
  rw [norm_div, e₁, e₂, f₁, f₂, norm_div, zpow_sub₀ hru, zpow_add₀ hru, zpow_add₀ hru, zpow_natCast, zpow_natCast]
  have : ‖h₂‖ ≠ 0 := norm_ne_zero_iff.2 hh₂0
  field_simp

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
