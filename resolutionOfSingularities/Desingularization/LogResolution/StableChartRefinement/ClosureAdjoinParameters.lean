import Desingularization.LogResolution.StableChartRefinement.ThetaAtZero
open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable abbrev adjoinParameters (Y : PushedValuation X) : IntermediateField k Ω := adjoinTuple K (Fin.append ![Y.u] Y.s')

noncomputable abbrev closureAdjoinParameters (Y : PushedValuation X) : IntermediateField k Ω := topologicalClosure (adjoinParameters Y)

theorem le_closureAdjoinParameters (Y : PushedValuation X) : K ≤ closureAdjoinParameters Y := le_sup_left.trans (le_topologicalClosure _)

theorem gaussVariable_mem_adjoinParameters (Y : PushedValuation X) : Y.u ∈ adjoinParameters Y := by
  have h := apply_mem_sup_adjoin_range K (Fin.append ![Y.u] Y.s') (Fin.castAdd X.e 0)
  simpa using h

theorem scaledParams_mem_adjoinParameters (Y : PushedValuation X) (i : Fin X.e) : Y.s' i ∈ adjoinParameters Y := by
  have h := apply_mem_sup_adjoin_range K (Fin.append ![Y.u] Y.s') (Fin.natAdd 1 i)
  simpa using h

theorem fieldRange_embedding_le_closureAdjoinParameters (hT : PresentedFunctionTateExpansion.{u}) (Y : PushedValuation X) : Y.Q.fieldRange ≤ closureAdjoinParameters Y := by
  rintro _ ⟨f, rfl⟩
  exact PushedFamilies.embedding_mem_of_isClosed hT Y (closureAdjoinParameters Y).toSubfield (isClosed_topologicalClosure _) (fun z hz => le_closureAdjoinParameters Y hz)
    (le_topologicalClosure _ (gaussVariable_mem_adjoinParameters Y)) (fun i => le_topologicalClosure _ ((adjoinParameters Y).div_mem (scaledParams_mem_adjoinParameters Y i) (gaussVariable_mem_adjoinParameters Y))) f

theorem exists_derivation_closureAdjoinParameters_extend (Y : PushedValuation X) (D₀ : Derivation k K Ω) (M : ℝ≥0) (hD₀ : ∀ f : K, ‖D₀ f‖₊ ≤ M * ‖(f : Ω)‖₊)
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
  obtain ⟨D₁, hK, hx, hb1⟩ := exists_derivation_adjoinTuple_extend_of_isGaussTuple hr (isGaussTuple_gaussVariable_append_scaledParams Y) D₀ M hD₀ _ hl
  obtain ⟨D₂, hE, hb2⟩ := exists_derivation_topologicalClosure_extend (adjoinParameters Y) D₁ M hb1
  refine ⟨D₂, fun f g hg => ?_, fun g hg => ?_, fun i g hg => ?_, hb2⟩
  · rw [hE ⟨f, (le_sup_left : K ≤ adjoinParameters Y) f.2⟩ g hg]
    exact hK f _ rfl
  · rw [hE ⟨Y.u, gaussVariable_mem_adjoinParameters Y⟩ g hg, hx (Fin.castAdd X.e 0) _ (by simp)]
    simp
  · rw [hE ⟨Y.s' i, scaledParams_mem_adjoinParameters Y i⟩ g hg, hx (Fin.natAdd 1 i) _ (by simp)]
    simp

end Desingularization.LogResolution.PushedBall.DerivationExtension
