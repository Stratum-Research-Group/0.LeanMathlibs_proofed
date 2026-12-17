import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingAtZero
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable abbrev adjoinParameters (Y : PushedEmbedding X) : IntermediateField k Ω := adjoinParams K (Fin.append ![Y.u] Y.s')

noncomputable abbrev closureAdjoinParameters (Y : PushedEmbedding X) : IntermediateField k Ω := topologicalClosure (adjoinParameters Y)

theorem le_closureAdjoinParameters (Y : PushedEmbedding X) : K ≤ closureAdjoinParameters Y := le_sup_left.trans (le_topologicalClosure _)

theorem gaussVariable_mem_adjoinParameters (Y : PushedEmbedding X) : Y.u ∈ adjoinParameters Y := by
  have h := mem_sup_adjoin_range_self K (Fin.append ![Y.u] Y.s') (Fin.castAdd X.e 0)
  simpa using h

theorem shiftParams_mem_adjoinParameters (Y : PushedEmbedding X) (i : Fin X.e) : Y.s' i ∈ adjoinParameters Y := by
  have h := mem_sup_adjoin_range_self K (Fin.append ![Y.u] Y.s') (Fin.natAdd 1 i)
  simpa using h

theorem fieldRange_embedding_le_closureAdjoinParameters (hT : HenselianIsRestrictedPowerSeries.{u}) (Y : PushedEmbedding X) : Y.Q.fieldRange ≤ closureAdjoinParameters Y := by
  rintro _ ⟨f, rfl⟩
  exact CompatibleFamilies.embedding_mem_of_isClosed hT Y (closureAdjoinParameters Y).toSubfield (isClosed_topologicalClosure _) (fun z hz => le_closureAdjoinParameters Y hz)
    (le_topologicalClosure _ (gaussVariable_mem_adjoinParameters Y)) (fun i => le_topologicalClosure _ ((adjoinParameters Y).div_mem (shiftParams_mem_adjoinParameters Y i) (gaussVariable_mem_adjoinParameters Y))) f

theorem exists_bounded_derivation_closureAdjoinParameters (Y : PushedEmbedding X) (D₀ : Derivation k K Ω) (M : ℝ≥0) (hD₀ : ∀ f : K, ‖D₀ f‖₊ ≤ M * ‖(f : Ω)‖₊)
    (lu : Ω) (hlu : ‖lu‖₊ ≤ M) :
    ∃ D₂ : Derivation k (closureAdjoinParameters Y) Ω, (∀ (f : K) (g : closureAdjoinParameters Y), (g : Ω) = f → D₂ g = D₀ f) ∧
      (∀ g : closureAdjoinParameters Y, (g : Ω) = Y.u → D₂ g = lu * Y.u) ∧ (∀ i (g : closureAdjoinParameters Y), (g : Ω) = Y.s' i → D₂ g = 0) ∧
      ∀ g : closureAdjoinParameters Y, ‖D₂ g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  have hr : ∀ i, 0 < (Fin.append ![Y.ru] 1 : Fin (1 + X.e) → ℝ≥0) i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; fin_cases j; simpa using Y.ru_pos
    · simp
  have hl : ∀ i, ‖(Fin.append ![lu] (0 : Fin X.e → Ω) : Fin (1 + X.e) → Ω) i‖₊ ≤ M := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; fin_cases j; simpa using hlu
    · simp
  obtain ⟨D₁, hK, hx, hb1⟩ := exists_bounded_derivation_ext_adjoin_of_isGaussTuple hr (isGaussTuple_gaussVariable_shiftParams Y) D₀ M hD₀ _ hl
  obtain ⟨D₂, hE, hb2⟩ := exists_bounded_derivation_ext_topologicalClosure (adjoinParameters Y) D₁ M hb1
  refine ⟨D₂, fun f g hg => ?_, fun g hg => ?_, fun i g hg => ?_, hb2⟩
  · rw [hE ⟨f, (le_sup_left : K ≤ adjoinParameters Y) f.2⟩ g hg]
    exact hK f _ rfl
  · rw [hE ⟨Y.u, gaussVariable_mem_adjoinParameters Y⟩ g hg, hx (Fin.castAdd X.e 0) _ (by simp)]
    simp
  · rw [hE ⟨Y.s' i, shiftParams_mem_adjoinParameters Y i⟩ g hg, hx (Fin.natAdd 1 i) _ (by simp)]
    simp

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
