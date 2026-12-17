import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem mem_adjoinTuple_append_single (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    u₀ ∈ adjoinTuple K₀ (Fin.append T ![u₀]) := by
  have e : Fin.append T ![u₀] (Fin.natAdd j 0) = u₀ := by simp
  exact (le_sup_right : adjoin k (Set.range (Fin.append T ![u₀])) ≤ adjoinTuple K₀ (Fin.append T ![u₀]))
    (IntermediateField.subset_adjoin k _ ⟨Fin.natAdd j 0, e⟩)

theorem isStableAt_familyOfEq_chartOfEq_of_append {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) {u₀ : Ω} (St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2))
    (hFF : ∀ t, (∀ f ∈ adjoinTuple K₀ T, (St'.family (Fin.castAdd 2 t)).g f = (St.family t).g f) ∧
      (St'.family (Fin.castAdd 2 t)).g u₀ = u₀)
    {s : ℕ} {u : Fin s → Ω} (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u))
    (FF' : Fin (n + 2) → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) a)
    (hFam : ∀ t, (∀ f ∈ adjoinTuple K₀ (Fin.append T ![u₀]), (FF' t).g f = (St'.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧
      IsStableAt κg C a (FF' t).g) (t : Fin n) :
    (∀ f ∈ adjoinTuple K₀ T, (familyOfEq hF (FF' (Fin.castAdd 2 t))).g f = (St.family t).g f) ∧
      (∀ i, (familyOfEq hF (FF' (Fin.castAdd 2 t))).g (Fin.append ![u₀] u i) = Fin.append ![u₀] u i) ∧
      IsStableAt κg (chartOfEq hF C) a (familyOfEq hF (FF' (Fin.castAdd 2 t))).g := by
  obtain ⟨h1, h2, h3⟩ := hFam (Fin.castAdd 2 t)
  refine ⟨fun f hf => ?_, fun i => ?_, by rw [familyOfEq_toAlgEquiv]; exact (isStableAt_chartOfEq_iff hF C a _).2 h3⟩
  · rw [familyOfEq_toAlgEquiv, h1 f (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀] hf)]; exact (hFF t).1 f hf
  · rw [familyOfEq_toAlgEquiv]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Matrix.cons_val_fin_one, h1 u₀ (mem_adjoinTuple_append_single K₀ T u₀)]; exact (hFF t).2
    · rw [Fin.append_right]; exact h2 i

theorem isStableAt_chartOfEq_of_isTorusAction (hTorStab : TorusStability k Ω) (hFamExt : FamiliesExtend k Ω) [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : IsLargeHahnField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (hN : 0 < N) {u₀ : Ω} (St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2))
    (hE' : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ (Fin.append T ![u₀]))) (hE : IsSmallFiniteTypeOverGround κg (adjoinTuple K₀ T))
    (ha' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])).val a 1)
    {s : ℕ} {u : Fin s → Ω} {c : Fin s → ℝ≥0} (hc : ∀ i, 0 < c i)
    (hGu : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) a).val u c)
    (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u)) (hCG : C.IsCenterOfFiniteType κg)
    (FF' : Fin (n + 2) → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) a)
    (hFam : ∀ t, (∀ f ∈ adjoinTuple K₀ (Fin.append T ![u₀]), (FF' t).g f = (St'.family t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧
      IsStableAt κg C a (FF' t).g)
    (hTor : ∀ (Φ : AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) a) i, Φ.IsTorusAction (adjoinTuple K₀ (Fin.append T ![u₀])) u i →
      IsStableAt κg C a Φ.g) :
    ∀ (Φ : AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u)) a) i, Φ.IsTorusAction (adjoinTuple K₀ T) (Fin.append ![u₀] u) i →
      IsStableAt κg (chartOfEq hF C) a Φ.g := by
  obtain ⟨hext, -⟩ := hFamExt κg hB (adjoinTuple K₀ (Fin.append T ![u₀])) N a hE' ha'
  obtain ⟨haU, -, htori⟩ := hext s u c hc hGu
  have hle := adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]
  have hcG : ∀ {F₁ F₂ : IntermediateField k Ω} (h : F₁ = F₂) (C₀ : ValuationChart (normValuation Ω) F₁), (chartOfEq h C₀).IsCenterOfFiniteType κg ↔ C₀.IsCenterOfFiniteType κg := by
    intro F₁ F₂ h C₀; rw [chartOfEq_def]; subst h; rfl
  refine isStableAt_of_isTorusAction_of_exists hTorStab hB (chartOfEq hF C) ((hcG hF C).2 hCG) hE hN (by rw [← hF]; exact haU) fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨t, l, hK₀, hT'⟩ := St'.tori (Fin.natAdd j 0)
    obtain ⟨h1, h2, h3⟩ := hFam t
    refine ⟨familyOfEq hF (FF' t), ⟨l, ?_, fun i' => ?_⟩,
      by rw [familyOfEq_toAlgEquiv]; exact (isStableAt_chartOfEq_iff hF C a _).2 h3⟩
    · rw [familyOfEq_toAlgEquiv]
      refine apply_eq_self_of_mem_adjoinTuple _ (fun f hf => ?_) (fun i => ?_)
      · rw [h1 f (hle ((le_sup_left : K₀ ≤ adjoinTuple K₀ T) hf))]; exact hK₀ f hf
      · rw [h1 _ (hle (apply_mem_adjoinTuple K₀ T i))]
        have := hT' (Fin.castAdd 1 i)
        rw [Fin.append_left] at this
        rw [this, if_neg]
        intro h; have := congrArg Fin.val h; simp at this; try omega
    · rw [familyOfEq_toAlgEquiv]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
      · obtain rfl : i' = 0 := Subsingleton.elim _ _
        simp only [Fin.append_left, Matrix.cons_val_fin_one, if_true]
        rw [h1 u₀ (mem_adjoinTuple_append_single K₀ T u₀)]
        have := hT' (Fin.natAdd j 0)
        simpa using this
      · simp only [Fin.append_right]
        rw [if_neg, h2 i']
        intro h; have := congrArg Fin.val h; simp at this; try omega
  · obtain ⟨τ, ⟨l, hfix, hscale⟩, -⟩ := htori i hN
    refine ⟨familyOfEq hF τ, ⟨l, fun f hf => ?_, fun i' => ?_⟩,
      by rw [familyOfEq_toAlgEquiv]; exact (isStableAt_chartOfEq_iff hF C a _).2 (hTor τ i ⟨l, hfix, hscale⟩)⟩
    · rw [familyOfEq_toAlgEquiv]; exact hfix f (hle hf)
    · rw [familyOfEq_toAlgEquiv]
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i'
      · obtain rfl : i' = 0 := Subsingleton.elim _ _
        simp only [Fin.append_left, Matrix.cons_val_fin_one]
        rw [if_neg, hfix u₀ (mem_adjoinTuple_append_single K₀ T u₀)]
        intro h; have := congrArg Fin.val h; simp at this; try omega
      · simp only [Fin.append_right]
        rw [hscale i']
        simp only [Fin.natAdd_inj]

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
