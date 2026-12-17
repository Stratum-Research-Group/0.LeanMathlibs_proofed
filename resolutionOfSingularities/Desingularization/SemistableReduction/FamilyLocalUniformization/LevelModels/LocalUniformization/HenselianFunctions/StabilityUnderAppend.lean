import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AdjoinSingletonAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_adjoinParams_append_last (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    u₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]) := by
  have e : Fin.append T ![u₀] (Fin.natAdd j 0) = u₀ := by simp
  exact (le_sup_right : adjoin k (Set.range (Fin.append T ![u₀])) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]))
    (IntermediateField.subset_adjoin k _ ⟨Fin.natAdd j 0, e⟩)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_isStableUnder_of_append {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ j T N a n) {u₀ : Ω} (St' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2))
    (hFF : ∀ t, (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T, (St'.family (Fin.castAdd 2 t)).g f = (St.family t).g f) ∧
      (St'.family (Fin.castAdd 2 t)).g u₀ = u₀)
    {s : ℕ} {u : Fin s → Ω} (hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u))
    (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u))
    (FF' : Fin (n + 2) → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u) a)
    (hFam : ∀ t, (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]), (FF' t).g f = (St'.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a (FF' t).g) (t : Fin n) :
    (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T, (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast hF (FF' (Fin.castAdd 2 t))).g f = (St.family t).g f) ∧
      (∀ i, (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast hF (FF' (Fin.castAdd 2 t))).g (Fin.append ![u₀] u i) = Fin.append ![u₀] u i) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast hF C) a (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast hF (FF' (Fin.castAdd 2 t))).g := by
  obtain ⟨h1, h2, h3⟩ := hFam (Fin.castAdd 2 t)
  refine ⟨fun f hf => ?_, fun i => ?_, by rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isStableUnder_chartCast_iff hF C a _).2 h3⟩
  · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut, h1 f (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_le_adjoinParams_append K₀ T ![u₀] hf)]
    exact (hFF t).1 f hf
  · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Matrix.cons_val_fin_one, h1 u₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_adjoinParams_append_last K₀ T u₀)]
      exact (hFF t).2
    · rw [Fin.append_right]
      exact h2 i

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isStableUnder_chartCast_of_isTorusAction_append (hTorStab : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StableAtOfTorusComposite k Ω) (hFamExt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions k Ω) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (hN : 0 < N) {u₀ : Ω} (St' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2))
    (hE' : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])))
    (ha' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])).val a 1)
    {s : ℕ} {u : Fin s → Ω} {c : Fin s → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hGu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) a).val u c)
    (hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u))
    (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u))
    (FF' : Fin (n + 2) → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u) a)
    (hFam : ∀ t, (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]), (FF' t).g f = (St'.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a (FF' t).g)
    (hTor : ∀ (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u) a) i, Φ.IsTorusAction (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) u i →
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a Φ.g) :
    ∀ (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u)) a) i, Φ.IsTorusAction (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) (Fin.append ![u₀] u) i →
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast hF C) a Φ.g := by
  obtain ⟨hext, -⟩ := hFamExt hB (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) N a hE' ha'
  obtain ⟨haU, -, htori⟩ := hext s u c hc hGu
  have hle := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_le_adjoinParams_append K₀ T ![u₀]
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isStableUnder_of_isTorusAction_of_exists hTorStab hB (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast hF C) hN (by rw [← hF]; exact haU) fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨t, l, hK₀, hT'⟩ := St'.tori (Fin.natAdd j 0)
    obtain ⟨h1, h2, h3⟩ := hFam t
    refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast hF (FF' t), ⟨l, ?_, fun i' => ?_⟩,
      by rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isStableUnder_chartCast_iff hF C a _).2 h3⟩
    · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.apply_eq_self_of_mem_adjoinParams _ (fun f hf => ?_) (fun i => ?_)
      · rw [h1 f (hle ((le_sup_left : K₀ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) hf))]
        exact hK₀ f hf
      · rw [h1 _ (hle (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_adjoinParams K₀ T i))]
        have := hT' (Fin.castAdd 1 i)
        rw [Fin.append_left] at this
        rw [this, if_neg]
        intro h; have := congrArg Fin.val h; simp at this; try omega
    · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
      · obtain rfl : i' = 0 := Subsingleton.elim _ _
        simp only [Fin.append_left, Matrix.cons_val_fin_one, if_true]
        rw [h1 u₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_adjoinParams_append_last K₀ T u₀)]
        have := hT' (Fin.natAdd j 0)
        simpa using this
      · simp only [Fin.append_right]
        rw [if_neg, h2 i']
        intro h; have := congrArg Fin.val h; simp at this; try omega
  · obtain ⟨τ, ⟨l, hfix, hscale⟩, -⟩ := htori i hN
    refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast hF τ, ⟨l, fun f hf => ?_, fun i' => ?_⟩,
      by rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isStableUnder_chartCast_iff hF C a _).2 (hTor τ i ⟨l, hfix, hscale⟩)⟩
    · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]
      exact hfix f (hle hf)
    · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.familyCast_aut]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
      · obtain rfl : i' = 0 := Subsingleton.elim _ _
        simp only [Fin.append_left, Matrix.cons_val_fin_one]
        rw [if_neg, hfix u₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_adjoinParams_append_last K₀ T u₀)]
        intro h; have := congrArg Fin.val h; simp at this; try omega
      · simp only [Fin.append_right]
        rw [hscale i']
        simp only [Fin.natAdd_inj]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
