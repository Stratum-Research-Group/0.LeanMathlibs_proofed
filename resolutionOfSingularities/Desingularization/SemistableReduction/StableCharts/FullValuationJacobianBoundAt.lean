import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.MonomialChartAboveThirdChart
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FieldRangeMonomialization

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem infLogJacobianValuation_firstChart_pos (X : ChartTowerData p K a FF ℓA) : 0 < X.C₁.infLogJacobianValuation := by
  have h := X.θ_lt
  rcases eq_or_ne X.C₁.infLogJacobianValuation 0 with h0 | h0
  · rw [h0] at h; simp at h
  · exact pos_iff_ne_zero.2 h0

theorem isFullValuation_fieldRange_of_jacobianBoundAt [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω)) (hJ : JacobianBoundAt p K a FF ℓA)
    (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (hE : HasLocalMonomialization (normValuation Ω) Y.Q.fieldRange) : IsFullValuation (normValuation Ω) Y.Q.fieldRange := by
  rw [← fieldRange_restrictAdjoinEmpty Y] at hE ⊢
  obtain ⟨A₁, R₁, hA₁, hC1, h3, hMu, hDen⟩ := exists_monomialChart_above_thirdChart hw Y hY hE
  have hb := isGaussTuple_fin_zero (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange)
    (![] : Fin 0 → Ω) (![] : Fin 0 → ℝ≥0)
  have hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinEmpty Y), (f : Ω) = f' → restrictAdjoinEmpty Y f' = Y.Q f := restrictAdjoinEmpty_eq_of_coe_eq Y
  have hQb : ∀ i (f' : adjoinEmpty Y), (f' : Ω) = (![] : Fin 0 → Ω) i → restrictAdjoinEmpty Y f' = (![] : Fin 0 → Ω) i :=
    fun i => i.elim0
  obtain ⟨e₁, d₁, τ, ν, hd₁, hτ, hν, hj, -, hmem, -⟩ := hJ X Y 0 ![] ![] (fun i => i.elim0) hb (restrictAdjoinEmpty Y) hQ hQb
    R₁ h3 hMu (fun i => i.elim0) A₁ hA₁ hC1 hDen
  have hne : ∃ C' J, R₁.IsDominatedBy C' ∧ R₁.IsLogJacobian C' J := by
    obtain ⟨J₀, h₀⟩ := ((Desingularization.SemistableReduction.Charts.TrivialOnBase.logJacobianExistsUniqueMul_of_isTrivialOnBase hw) _ R₁ R₁ (MonomialChart.IsDominatedBy.refl R₁)).1
    exact ⟨R₁, J₀, MonomialChart.IsDominatedBy.refl R₁, h₀⟩
  refine ⟨R₁, lt_of_lt_of_le (infLogJacobianValuation_firstChart_pos X) (Desingularization.SemistableReduction.Charts.LogJacobian.le_infLogJacobianValuation hne fun R'' J hLE hJac => ?_)⟩
  have h3'' : ∀ f : adjoinEmpty Y, (f : Ω) ∈ X.C₃.R → restrictAdjoinEmpty Y f ∈ R''.R ∧ (X.C₃.IsMonomial f → R''.IsMonomial (restrictAdjoinEmpty Y f)) :=
    fun f hf => ⟨hLE.localRing_le (h3 f hf).1, fun hm => hLE.isMonomial ((h3 f hf).2 hm)⟩
  obtain ⟨e'', d'', τ'', ν'', hd'', hτ'', hν'', hj'', hb'', -, -⟩ := hJ X Y 0 ![] ![] (fun i => i.elim0) hb
    (restrictAdjoinEmpty Y) hQ hQb R'' h3'' (hLE.isMonomial hMu) (fun i => i.elim0) A₁ hA₁ hC1 (hDen.of_isDominatedBy hLE)
  have htD : ∀ i, X.C₁.coordinates i ∈ adjoinEmpty Y := fun i => mem_adjoinEmpty_of_mem Y (X.C₁.mem_field_of_mem_localRing (X.C₁.coordinates_mem i))
  have hnD : ∀ i, X.C₁.logNormalizer i ∈ adjoinEmpty Y := by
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
  calc X.C₁.infLogJacobianValuation ≤ _ := hb''
    _ = _ := hfac
    _ ≤ ‖J‖₊ * 1 := mul_le_mul_of_nonneg_left h1 bot_le
    _ = ‖J‖₊ := mul_one _

end
end FieldRangeMonomialization
end Desingularization.SemistableReduction.FormalFlows
