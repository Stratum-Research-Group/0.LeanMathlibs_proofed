import Desingularization.SemistableReduction.StableCharts.PointAtZero
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

noncomputable abbrev adjoinUAndS (Y : PushedEmbedding X) : IntermediateField k Ω := adjoinTuple K (Fin.append ![Y.u] Y.s')

noncomputable abbrev closureAdjoinUAndS (Y : PushedEmbedding X) : IntermediateField k Ω := topologicalClosure (adjoinUAndS Y)

theorem le_closureAdjoinUAndS (Y : PushedEmbedding X) : K ≤ closureAdjoinUAndS Y := le_sup_left.trans (le_topologicalClosure _)

theorem parameter_mem_adjoinUAndS (Y : PushedEmbedding X) : Y.u ∈ adjoinUAndS Y := by
  have h := mem_sup_adjoin_range_self K (Fin.append ![Y.u] Y.s') (Fin.castAdd X.e 0)
  simpa using h

theorem pushVariables_mem_adjoinUAndS (Y : PushedEmbedding X) (i : Fin X.e) : Y.s' i ∈ adjoinUAndS Y := by
  have h := mem_sup_adjoin_range_self K (Fin.append ![Y.u] Y.s') (Fin.natAdd 1 i)
  simpa using h

theorem fieldRange_embedding_le_closureAdjoinUAndS (hT : HenselianFunctionsAreRestrictedPowerSeries.{u}) (Y : PushedEmbedding X) : Y.Q.fieldRange ≤ closureAdjoinUAndS Y := by
  rintro _ ⟨f, rfl⟩
  exact ProductChartPushforward.embedding_mem_of_isClosed hT Y (closureAdjoinUAndS Y).toSubfield (isClosed_topologicalClosure _) (fun z hz => le_closureAdjoinUAndS Y hz)
    (le_topologicalClosure _ (parameter_mem_adjoinUAndS Y)) (fun i => le_topologicalClosure _ ((adjoinUAndS Y).div_mem (pushVariables_mem_adjoinUAndS Y i) (parameter_mem_adjoinUAndS Y))) f

theorem exists_derivation_closureAdjoinUAndS_extending (Y : PushedEmbedding X) (D₀ : Derivation k K Ω) (M : ℝ≥0) (hD₀ : ∀ f : K, ‖D₀ f‖₊ ≤ M * ‖(f : Ω)‖₊)
    (lu : Ω) (hlu : ‖lu‖₊ ≤ M) :
    ∃ D₂ : Derivation k (closureAdjoinUAndS Y) Ω, (∀ (f : K) (g : closureAdjoinUAndS Y), (g : Ω) = f → D₂ g = D₀ f) ∧
      (∀ g : closureAdjoinUAndS Y, (g : Ω) = Y.u → D₂ g = lu * Y.u) ∧ (∀ i (g : closureAdjoinUAndS Y), (g : Ω) = Y.s' i → D₂ g = 0) ∧
      ∀ g : closureAdjoinUAndS Y, ‖D₂ g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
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
  obtain ⟨D₁, hK, hx, hb1⟩ := exists_derivation_extension_of_isGaussTuple hr (isGaussTuple_parameter_pushVariables Y) D₀ M hD₀ _ hl
  obtain ⟨D₂, hE, hb2⟩ := exists_derivation_extension_topologicalClosure (adjoinUAndS Y) D₁ M hb1
  refine ⟨D₂, fun f g hg => ?_, fun g hg => ?_, fun i g hg => ?_, hb2⟩
  · rw [hE ⟨f, (le_sup_left : K ≤ adjoinUAndS Y) f.2⟩ g hg]
    exact hK f _ rfl
  · rw [hE ⟨Y.u, parameter_mem_adjoinUAndS Y⟩ g hg, hx (Fin.castAdd X.e 0) _ (by simp)]
    simp
  · rw [hE ⟨Y.s' i, pushVariables_mem_adjoinUAndS Y i⟩ g hg, hx (Fin.natAdd 1 i) _ (by simp)]
    simp

end Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
