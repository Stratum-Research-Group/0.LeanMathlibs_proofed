import Mathlib
import Foliation.Statement.AnyRankReduction

open AlgebraicGeometry CategoryTheory IsLocalRing Foliation.Statement RationalCharts

universe u

namespace Foliation.Statement

theorem isStronglyGood_of_maximalIdeal_eq_bot {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]
    (hm : maximalIdeal O = ⊥) (TT : Submodule O (Derivation k O O)) : IsStronglyGood TT := by
  refine ⟨0, 0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, ⟨fun j => Fin.elim0 j, ?_, fun b _ j => Fin.elim0 j⟩,
    ⟨fun i => Fin.elim0 i, ?_, fun b _ i => Fin.elim0 i⟩, fun j => Fin.elim0 j, ?_⟩
  · intro Y hY
    refine ⟨Fin.elim0, ?_⟩
    have hY0 : Y = 0 := by
      ext a
      have := hY.2 a
      rw [hm] at this
      simpa using this
    simp [hY0]
  · intro g hg
    refine ⟨Fin.elim0, ?_⟩
    have := hg.1
    rw [hm] at this
    simp [(Submodule.mem_bot O).1 this]
  · intro cv hcv
    exact absurd (funext fun j => Fin.elim0 j) hcv

theorem foliationStalk_bot (k : Type u) [Field k] (x : Spec (.of k)) :
    letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
    foliationStalk (𝟙 (Spec (.of k))) ⊥ x = ⊥ := by
  letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
  letI := stalkAlgebra (𝟙 (Spec (.of k))) x
  ext θ
  rw [Submodule.mem_bot]
  constructor
  · rintro ⟨D, hD, h⟩
    rw [Submodule.mem_bot] at hD
    subst hD
    ext a
    apply IsFractionRing.injective ((Spec (.of k)).presheaf.stalk x) (Spec (.of k)).functionField
    simpa using h a
  · rintro rfl
    exact ⟨0, Submodule.zero_mem _, fun a => by simp⟩

theorem isGoodPoint_spec (k : Type u) [Field k] (x : Spec (.of k)) :
    letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
    IsGoodPoint (𝟙 (Spec (.of k))) ⊥ x := by
  letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
  obtain rfl : x = genericPoint (Spec (.of k)) := Subsingleton.elim _ _
  refine ⟨(inferInstance : IsRegularLocalRing (Spec (.of k)).functionField), ?_⟩
  letI := stalkAlgebra (𝟙 (Spec (.of k))) (genericPoint (Spec (.of k)))
  have hTT := foliationStalk_bot k (genericPoint (Spec (.of k)))
  refine ⟨?_, ?_, ?_⟩
  · rw [hTT]; exact Module.Free.of_subsingleton _ _
  · rw [hTT]; infer_instance
  · exact isStronglyGood_of_maximalIdeal_eq_bot IsLocalRing.maximalIdeal_eq_bot _

theorem bad_spec_empty (k : Type u) [Field k] :
    letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
    badLocus (𝟙 (Spec (.of k))) ⊥ = ∅ := by
  letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
  ext x
  simp only [badLocus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact isGoodPoint_spec k x

theorem foliationReductionAnyRank_hypotheses_satisfiable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (h : FoliationReductionAnyRank.{u}) :
    letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
    HasReductionOver (𝟙 (Spec (.of k))) ⊥ ∅ isClosed_empty := by
  letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
  refine h k (Spec (.of k)) (𝟙 _) ⊥ ?_ ∅ isClosed_empty ?_ ?_
  · intro D hD E hE
    rw [Submodule.mem_bot] at hD ⊢
    simp [hD]
  · intro hu
    exact (Set.eq_empty_iff_forall_notMem.1 hu.symm) (genericPoint _) trivial
  · intro x _
    exact (isGoodPoint_spec k x).2

theorem foliationReductionAnyRankBadLocus_applies (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (h : FoliationReductionAnyRankBadLocus.{u}) :
    letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
    ∃ hB : IsClosed (badLocus (𝟙 (Spec (.of k))) ⊥), badLocus (𝟙 (Spec (.of k))) ⊥ ≠ Set.univ ∧
      HasReductionOver (𝟙 (Spec (.of k))) ⊥ (badLocus (𝟙 (Spec (.of k))) ⊥) hB := by
  letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
  exact h k (Spec (.of k)) (𝟙 _) ⊥ (by intro D hD E hE; rw [Submodule.mem_bot] at hD ⊢; simp [hD])

theorem isSncAt_X (k : Type u) [Field k] :
    IsSncAt (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) (Ideal.span {Polynomial.X}) := by
  intro c _ hsum j
  fin_cases j
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two] at hsum
  rw [Ideal.mem_span_singleton]
  exact (mul_dvd_mul_iff_right Polynomial.X_ne_zero).1 hsum

theorem not_isSncAt_X_sq (k : Type u) [Field k] :
    ¬ IsSncAt (fun _ : Fin 1 => (Polynomial.X ^ 2 : Polynomial k)) (Ideal.span {Polynomial.X}) := by
  intro h
  have hX2 : (Polynomial.X ^ 2 : Polynomial k) ∈ Ideal.span {Polynomial.X} :=
    Ideal.mem_span_singleton.2 (dvd_pow_self _ two_ne_zero)
  have h1 := h (fun _ => 1) (fun j hj => absurd hX2 hj)
    (by simp [Ideal.span_singleton_pow]) 0
  rw [Ideal.mem_span_singleton] at h1
  exact Polynomial.not_isUnit_X (isUnit_of_dvd_one h1)

theorem genericPoint_notMem_singularLocus {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField)) :
    genericPoint X ∉ singularLocus f F := by
  simp only [singularLocus, Set.mem_ofPred_eq, not_not]
  refine ⟨(inferInstance : IsRegularLocalRing X.functionField), ?_⟩
  letI := stalkAlgebra f (genericPoint X)
  exact Submodule.exists_isCompl (K := X.functionField) (foliationStalk f F (genericPoint X))

theorem singularLocus_spec_empty (k : Type u) [Field k] :
    letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
    singularLocus (𝟙 (Spec (.of k))) ⊥ = ∅ := by
  letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
  ext x
  simp only [singularLocus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  refine ⟨(isGoodPoint_spec k x).1, ?_⟩
  letI := stalkAlgebra (𝟙 (Spec (.of k))) x
  exact ⟨⊤, by rw [foliationStalk_bot k x]; exact isCompl_bot_top⟩

theorem foliationReductionAnyRankSingularLocus_applies (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (h : FoliationReductionAnyRankSingularLocus.{u}) :
    letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
    ∃ hS : IsClosed (singularLocus (𝟙 (Spec (.of k))) ⊥), singularLocus (𝟙 (Spec (.of k))) ⊥ ≠ Set.univ ∧
      HasReductionOver (𝟙 (Spec (.of k))) ⊥ (singularLocus (𝟙 (Spec (.of k))) ⊥) hS := by
  letI := functionFieldAlgebra (𝟙 (Spec (.of k)))
  exact h k (Spec (.of k)) (𝟙 _) ⊥ (by intro D hD E hE; rw [Submodule.mem_bot] at hD ⊢; simp [hD])

end Foliation.Statement
