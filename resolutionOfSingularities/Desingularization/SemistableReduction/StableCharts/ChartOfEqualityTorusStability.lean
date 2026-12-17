import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GaussTupleAppendSingle
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_adjoinTuple_append_singleton (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    u₀ ∈ adjoinTuple K₀ (Fin.append T ![u₀]) := by
  have e : Fin.append T ![u₀] (Fin.natAdd j 0) = u₀ := by simp
  exact (le_sup_right : adjoin k (Set.range (Fin.append T ![u₀])) ≤ adjoinTuple K₀ (Fin.append T ![u₀]))
    (IntermediateField.subset_adjoin k _ ⟨Fin.natAdd j 0, e⟩)

theorem familyOfEq_castAdd_fixes_and_stableAt {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FormalFlowConfiguration K₀ j T N a n) {u₀ : Ω} (St' : FormalFlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2))
    (hFF : ∀ t, (∀ f ∈ adjoinTuple K₀ T, (St'.family (Fin.castAdd 2 t)).g f = (St.family t).g f) ∧
      (St'.family (Fin.castAdd 2 t)).g u₀ = u₀)
    {s : ℕ} {u : Fin s → Ω} (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (C : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u))
    (FF' : Fin (n + 2) → IsometricFamily (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) a)
    (hFam : ∀ t, (∀ f ∈ adjoinTuple K₀ (Fin.append T ![u₀]), (FF' t).g f = (St'.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧
      StableAt C a (FF' t).g) (t : Fin n) :
    (∀ f ∈ adjoinTuple K₀ T, (familyOfEq hF (FF' (Fin.castAdd 2 t))).g f = (St.family t).g f) ∧
      (∀ i, (familyOfEq hF (FF' (Fin.castAdd 2 t))).g (Fin.append ![u₀] u i) = Fin.append ![u₀] u i) ∧
      StableAt (chartOfEq hF C) a (familyOfEq hF (FF' (Fin.castAdd 2 t))).g := by
  obtain ⟨h1, h2, h3⟩ := hFam (Fin.castAdd 2 t)
  refine ⟨fun f hf => ?_, fun i => ?_, by rw [familyOfEq_toAlgEquiv]; exact (stableAt_chartOfEq hF C a _).2 h3⟩
  · rw [familyOfEq_toAlgEquiv, h1 f (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀] hf)]; exact (hFF t).1 f hf
  · rw [familyOfEq_toAlgEquiv]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Matrix.cons_val_fin_one, h1 u₀ (mem_adjoinTuple_append_singleton K₀ T u₀)]; exact (hFF t).2
    · rw [Fin.append_right]; exact h2 i

theorem stableAt_chartOfEq_of_isTorus (hTorStab : StableAtOfTorusComposite k Ω) (hFamExt : FamiliesExtendToGaussExtensions k Ω) [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : LargeField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (hN : 0 < N) {u₀ : Ω} (St' : FormalFlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2))
    (hE' : Algebra.EssFiniteType k (adjoinTuple K₀ (Fin.append T ![u₀])))
    (ha' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1)
    {s : ℕ} {u : Fin s → Ω} {c : Fin s → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hGu : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) a).val u c)
    (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (C : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u))
    (FF' : Fin (n + 2) → IsometricFamily (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) a)
    (hFam : ∀ t, (∀ f ∈ adjoinTuple K₀ (Fin.append T ![u₀]), (FF' t).g f = (St'.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧
      StableAt C a (FF' t).g)
    (hTor : ∀ (Φ : IsometricFamily (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) a) i, Φ.IsTorus (adjoinTuple K₀ (Fin.append T ![u₀])) u i →
      StableAt C a Φ.g) :
    ∀ (Φ : IsometricFamily (adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u)) a) i, Φ.IsTorus (adjoinTuple K₀ T) (Fin.append ![u₀] u) i →
      StableAt (chartOfEq hF C) a Φ.g := by
  obtain ⟨hext, -⟩ := hFamExt hB (adjoinTuple K₀ (Fin.append T ![u₀])) N a hE' ha'
  obtain ⟨haU, -, htori⟩ := hext s u c hc hGu
  have hle := adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]
  refine stableAt_of_isTorus hTorStab hB (chartOfEq hF C) hN (by rw [← hF]; exact haU) fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨t, l, hK₀, hT'⟩ := St'.tori (Fin.natAdd j 0)
    obtain ⟨h1, h2, h3⟩ := hFam t
    refine ⟨familyOfEq hF (FF' t), ⟨l, ?_, fun i' => ?_⟩,
      by rw [familyOfEq_toAlgEquiv]; exact (stableAt_chartOfEq hF C a _).2 h3⟩
    · rw [familyOfEq_toAlgEquiv]
      refine apply_eq_self_of_mem_adjoinTuple _ (fun f hf => ?_) (fun i => ?_)
      · rw [h1 f (hle ((le_sup_left : K₀ ≤ adjoinTuple K₀ T) hf))]; exact hK₀ f hf
      · rw [h1 _ (hle (mem_adjoinTuple K₀ T i))]
        have := hT' (Fin.castAdd 1 i)
        rw [Fin.append_left] at this
        rw [this, if_neg]
        intro h; have := congrArg Fin.val h; simp at this; try omega
    · rw [familyOfEq_toAlgEquiv]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
      · obtain rfl : i' = 0 := Subsingleton.elim _ _
        simp only [Fin.append_left, Matrix.cons_val_fin_one, if_true]
        rw [h1 u₀ (mem_adjoinTuple_append_singleton K₀ T u₀)]
        have := hT' (Fin.natAdd j 0)
        simpa using this
      · simp only [Fin.append_right]
        rw [if_neg, h2 i']
        intro h; have := congrArg Fin.val h; simp at this; try omega
  · obtain ⟨τ, ⟨l, hfix, hscale⟩, -⟩ := htori i hN
    refine ⟨familyOfEq hF τ, ⟨l, fun f hf => ?_, fun i' => ?_⟩,
      by rw [familyOfEq_toAlgEquiv]; exact (stableAt_chartOfEq hF C a _).2 (hTor τ i ⟨l, hfix, hscale⟩)⟩
    · rw [familyOfEq_toAlgEquiv]; exact hfix f (hle hf)
    · rw [familyOfEq_toAlgEquiv]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
      · obtain rfl : i' = 0 := Subsingleton.elim _ _
        simp only [Fin.append_left, Matrix.cons_val_fin_one]
        rw [if_neg, hfix u₀ (mem_adjoinTuple_append_singleton K₀ T u₀)]
        intro h; have := congrArg Fin.val h; simp at this; try omega
      · simp only [Fin.append_right]
        rw [hscale i']
        simp only [Fin.natAdd_inj]

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
