import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationChartMonomialDenominators
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace AdjoinEmptyPoint

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem firstChart_expNegEps_pos (X : ChartTower p K a FF ℓA) : 0 < X.C₁.expNegEps := by
  have h := X.θ_lt
  rcases eq_or_ne X.C₁.expNegEps 0 with h0 | h0
  · rw [h0] at h; simp at h
  · exact pos_iff_ne_zero.2 h0

theorem isFull_fieldRange_of_hasMonomialLocalUniformization [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) (hDiv : ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) (hJ : JacobianBoundFor p K a FF ℓA)
    (Y : PushedEmbedding X) (hY : PreservesCenterAndLowersCorank Y) (hE : HasMonomialLocalUniformization (normValuation Ω) Y.Q.fieldRange) : IsFull (normValuation Ω) Y.Q.fieldRange := by
  rw [← fieldRange_pointOnAdjoinEmpty Y] at hE ⊢
  obtain ⟨A₁, R₁, hA₁, hC1, h3, hMu, hDen⟩ := exists_valuationChart_hasMonomialDenominatorsOver hw Y hY hE
  have hb := isGaussTuple_fin_zero (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange)
    (![] : Fin 0 → Ω) (![] : Fin 0 → ℝ≥0)
  have hQ : ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinEmpty Y), (f : Ω) = f' → pointOnAdjoinEmpty Y f' = Y.Q f := pointOnAdjoinEmpty_eq_embedding Y
  have hQb : ∀ i (f' : adjoinEmpty Y), (f' : Ω) = (![] : Fin 0 → Ω) i → pointOnAdjoinEmpty Y f' = (![] : Fin 0 → Ω) i :=
    fun i => i.elim0
  obtain ⟨e₁, d₁, τ, ν, hd₁, hτ, hν, hj, -, hmem, -⟩ := hJ X Y 0 ![] ![] (fun i => i.elim0) hb (pointOnAdjoinEmpty Y) hQ hQb
    R₁ h3 hMu (fun i => i.elim0) A₁ hA₁ hC1 hDen
  have hne : ∃ C' J, R₁.IsRefinedBy C' ∧ R₁.IsLogJacobian C' J := by
    obtain ⟨J₀, h₀⟩ := ((Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.logJacobianExistsAndMultiplicative_of_isGround hw hDiv) _ R₁ R₁ (ValuationChart.IsRefinedBy.refl R₁)).1
    exact ⟨R₁, J₀, ValuationChart.IsRefinedBy.refl R₁, h₀⟩
  refine ⟨R₁, lt_of_lt_of_le (firstChart_expNegEps_pos X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians.le_expNegEps_of_forall_le hne fun R'' J hLE hJac => ?_)⟩
  have h3'' : ∀ f : adjoinEmpty Y, (f : Ω) ∈ X.C₃.R → pointOnAdjoinEmpty Y f ∈ R''.R ∧ (X.C₃.IsMonomial f → R''.IsMonomial (pointOnAdjoinEmpty Y f)) :=
    fun f hf => ⟨hLE.ring_le (h3 f hf).1, fun hm => hLE.isMonomial ((h3 f hf).2 hm)⟩
  obtain ⟨e'', d'', τ'', ν'', hd'', hτ'', hν'', hj'', hb'', -, -⟩ := hJ X Y 0 ![] ![] (fun i => i.elim0) hb
    (pointOnAdjoinEmpty Y) hQ hQb R'' h3'' (hLE.isMonomial hMu) (fun i => i.elim0) A₁ hA₁ hC1 (hDen.trans_isRefinedBy hLE)
  have htD : ∀ i, X.C₁.coord i ∈ adjoinEmpty Y := fun i => mem_adjoinEmpty_of_mem_base Y (X.C₁.mem_field_of_mem_ring (X.C₁.coord_mem i))
  have hnD : ∀ i, X.C₁.logScale i ∈ adjoinEmpty Y := by
    intro i
    rcases i with i | i
    · exact htD (Sum.inl i)
    · exact (adjoinEmpty Y).one_mem
  have hττ : τ'' = τ := by
    funext i
    rcases i with i | j
    · exact Subtype.ext ((hτ'' i ⟨_, htD i⟩ rfl).trans (hτ i ⟨_, htD i⟩ rfl).symm)
    · exact Subtype.ext ((hj'' j).1.trans (hj j).1.symm)
  have hνν : ν'' = ν := by
    funext i
    rcases i with i | j
    · exact Subtype.ext ((hν'' i ⟨_, hnD i⟩ rfl).trans (hν i ⟨_, hnD i⟩ rfl).symm)
    · exact Subtype.ext ((hj'' j).2.trans (hj j).2.symm)
  subst hττ hνν
  have hfac := nnnorm_det_derivation_eq_mul_logJacobian hw R₁ R'' hJac e₁ e'' d₁ hd₁ d'' hd'' τ'' ν''
  have h1 : ‖Matrix.det (Matrix.of fun i j => d₁ (e₁ j) (τ'' i) / (ν'' i : Ω))‖₊ ≤ 1 := by
    have := R₁.valuation_le_one hmem
    rwa [NormedField.valuation_apply] at this
  rw [NormedField.valuation_apply]
  calc X.C₁.expNegEps ≤ _ := hb''
    _ = _ := hfac
    _ ≤ ‖J‖₊ * 1 := mul_le_mul_of_nonneg_left h1 bot_le
    _ = ‖J‖₊ := mul_one _

end
end AdjoinEmptyPoint
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
