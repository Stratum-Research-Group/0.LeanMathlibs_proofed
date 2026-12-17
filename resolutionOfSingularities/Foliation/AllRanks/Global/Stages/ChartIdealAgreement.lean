import Foliation.AllRanks.Global.Stages.ChartIdealDescentProperties

noncomputable section

namespace Foliation.AllRanks.Global.Stages

namespace IdealDescent

open Desingularization.LogRegularModels Compat.Torification

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem spanIn_subset_of_subset_spanIn {L : Subalgebra k E} {S T : Set E} (h : S ⊆ spanIn L T) : spanIn L S ⊆ spanIn L T := by
  intro x hx
  unfold spanIn at hx h ⊢
  exact (Submodule.span_le.mpr h) hx

theorem spanIn_mono {L : Subalgebra k E} {S T : Set E} (h : S ⊆ T) : spanIn L S ⊆ spanIn L T := by
  intro x hx
  unfold spanIn at hx ⊢
  exact Submodule.span_mono h hx

theorem autImage_autImage_symm (σ : E ≃ₐ[K] E) (B : Subalgebra k E) : autImage K σ (autImage K σ.symm B) = B := by
  have h := Foliation.AllRanks.Global.Stages.IdealDescent.autImage_symm_autImage σ.symm B
  rwa [AlgEquiv.symm_symm] at h

theorem spanIn_locE_eq_of_le_normal (CS : ChartFamily k E) (jA : CS.ι → Set E) (H : DescentHypotheses K CS jA) (a c : CS.ι) (ρ : E ≃ₐ[K] E)
    {B'' : Subalgebra k E} (Q'' : Ideal B'') (hQ'' : Q''.IsPrime) (hA : CS.chart a ≤ B'')
    (hC : autImage K ρ (CS.chart c) ≤ B'') (hn : IsNormalDomE B'') :
    spanIn (locE B'' Q'') (jA a) = spanIn (locE B'' Q'') (ρ '' jA c) := by
  obtain ⟨h1, h2, h3⟩ := H
  obtain ⟨⟨Ia, hIa⟩, _⟩ := h1 a
  obtain ⟨⟨Ic, hIc⟩, _⟩ := h1 c
  let C := fibreProductNormalization K (CS.chart a) (CS.chart c) ρ
  have hCB'' : C ≤ B'' := normE_le_of_isNormalDomE (Algebra.adjoin_le (Set.union_subset hA hC)) hn
  have hBaC : CS.chart a ≤ C := fun z hz => self_le_normE _ (Algebra.subset_adjoin (Or.inl hz))
  have hρC : autImage K ρ (CS.chart c) ≤ C := fun z hz => self_le_normE _ (Algebra.subset_adjoin (Or.inr hz))
  let P'' : Ideal C := Q''.comap (Subalgebra.inclusion hCB'')
  have hP'' : P''.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨B3, Q3, hQ3p, hCB3, _, hQ3, e1, _, hspan⟩ := h3 a c ρ P'' hP''
  obtain ⟨f1, _⟩ := h2 a c ρ P'' hP''
  have hCB3e : IsEtaleOverAt C B3 (idealSet Q3) := isEtaleOverAt_cancel hQ3p f1 e1 hCB3 hQ3
  have hS1 : jA a ⊆ (C : Set E) := by
    intro z hz; rw [hIa] at hz; exact hBaC (idealSet_subset Ia hz)
  have hS2 : ρ '' jA c ⊆ (C : Set E) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hIc] at hz
    exact hρC (apply_mem_autImage_of_mem K ρ (idealSet_subset Ic hz))
  have hmono := locE_comap_le hCB'' Q''
  have d12 : jA a ⊆ spanIn (locE B'' Q'') (ρ '' jA c) := by
    intro x hx
    have hx3 : x ∈ spanIn (locE B3 Q3) (ρ '' jA c) := by rw [← hspan]; exact subset_spanIn _ _ hx
    exact spanIn_subset_spanIn_of_le hmono _
      (mem_spanIn_locE_of_isEtaleOverAt_contraction hQ3p hCB3e hP'' hQ3.symm hS2 (le_locE C P'' (hS1 hx)) hx3)
  have d21 : ρ '' jA c ⊆ spanIn (locE B'' Q'') (jA a) := by
    intro x hx
    have hx3 : x ∈ spanIn (locE B3 Q3) (jA a) := by rw [hspan]; exact subset_spanIn _ _ hx
    exact spanIn_subset_spanIn_of_le hmono _
      (mem_spanIn_locE_of_isEtaleOverAt_contraction hQ3p hCB3e hP'' hQ3.symm hS1 (le_locE C P'' (hS2 hx)) hx3)
  exact Set.Subset.antisymm (IdealDescent.spanIn_subset_of_subset_spanIn d12) (IdealDescent.spanIn_subset_of_subset_spanIn d21)

theorem spanIn_locE_eq_of_aut_le_normal (CS : ChartFamily k E) (jA : CS.ι → Set E) (H : DescentHypotheses K CS jA) (a c : CS.ι) (σ τ : E ≃ₐ[K] E)
    {B'' : Subalgebra k E} (Q'' : Ideal B'') (hQ'' : Q''.IsPrime) (hA : autImage K σ (CS.chart a) ≤ B'')
    (hC : autImage K τ (CS.chart c) ≤ B'') (hn : IsNormalDomE B'') :
    spanIn (locE B'' Q'') (σ '' jA a) = spanIn (locE B'' Q'') (τ '' jA c) := by
  have hA0 : CS.chart a ≤ autImage K σ.symm B'' := by
    intro x hx
    rw [Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff, AlgEquiv.symm_symm]
    exact hA (apply_mem_autImage_of_mem K σ hx)
  have hC0 : autImage K (σ.symm * τ) (CS.chart c) ≤ autImage K σ.symm B'' := by
    rw [Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul]; exact Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ.symm hC
  have h0 := spanIn_locE_eq_of_le_normal K CS jA H a c (σ.symm * τ) (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ.symm Q'') (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal_isPrime σ.symm hQ'') hA0 hC0
    (isNormalDomE_autImage K σ.symm hn)
  have h1 : σ '' spanIn (locE (autImage K σ.symm B'') (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ.symm Q'')) (jA a) =
      σ '' spanIn (locE (autImage K σ.symm B'') (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ.symm Q'')) ((σ.symm * τ : E ≃ₐ[K] E) '' jA c) := by
    rw [h0]
  rw [Foliation.AllRanks.Global.Stages.IdealDescent.image_spanIn, Foliation.AllRanks.Global.Stages.IdealDescent.image_spanIn, Foliation.AllRanks.Global.Stages.IdealDescent.locE_autImage_autImageIdeal, autImage_autImage_symm] at h1
  have e : σ '' ((σ.symm * τ : E ≃ₐ[K] E) '' jA c) = τ '' jA c := by
    rw [Set.image_image]
    congr 1
    funext y
    show σ (σ.symm (τ y)) = τ y
    exact σ.apply_symm_apply _
  rw [e] at h1
  exact h1

end IdealDescent

end Foliation.AllRanks.Global.Stages

end
