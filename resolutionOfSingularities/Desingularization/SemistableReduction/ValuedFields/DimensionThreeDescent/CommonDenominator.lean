import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.SmallNormApproximation
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem sup_closure_range (K : Subfield Kb) (S : Set Kb) :
    (K ⊔ Subfield.closure S : Subfield Kb) = (IntermediateField.adjoin K S).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union]
  congr 1
  have hrange : Set.range (algebraMap K Kb) = (K : Set Kb) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hrange, Subfield.closure_eq]

theorem exists_eq_div {e : ℕ} (K : Subfield Kb) (s : Fin e → Kb) {x : Kb}
    (hx : x ∈ (K ⊔ Subfield.closure (Set.range s) : Subfield Kb)) :
    ∃ P Q : MvPolynomial (Fin e) K, MvPolynomial.aeval s Q ≠ 0 ∧
      x * MvPolynomial.aeval s Q = MvPolynomial.aeval s P := by
  rw [sup_closure_range] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨P, rfl⟩ := ha
  obtain ⟨Q, rfl⟩ := hb
  by_cases hQ : MvPolynomial.aeval s Q = 0
  · refine ⟨0, 1, by simp, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hQ ⊢
    rw [hQ, div_zero, zero_mul, map_zero]
  · refine ⟨P, Q, hQ, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hQ ⊢
    field_simp

theorem exists_common_denominator {e r : ℕ} (K : Subfield Kb) (s : Fin e → Kb) (c : Fin r → Kb)
    (hc : ∀ i, c i ∈ (K ⊔ Subfield.closure (Set.range s) : Subfield Kb)) :
    ∃ (Q : MvPolynomial (Fin e) K) (A : Fin r → MvPolynomial (Fin e) K),
      MvPolynomial.aeval s Q ≠ 0 ∧ ∀ i, c i * MvPolynomial.aeval s Q = MvPolynomial.aeval s (A i) := by
  choose P Q hQ hPQ using fun i => exists_eq_div K s (hc i)
  classical
  refine ⟨∏ i, Q i, fun i => P i * ∏ k ∈ Finset.univ.erase i, Q k, ?_, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hQ i
  · rw [map_prod, map_mul, map_prod, ← hPQ i,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring

theorem norm_aeval_le {e : ℕ} (K : Subfield Kb) (s : Fin e → Kb) (hs : ∀ i, ‖s i‖ ≤ 1)
    (A : MvPolynomial (Fin e) K) {B : ℝ} (hB : 0 ≤ B) (hA : ∀ I, ‖((A.coeff I : K) : Kb)‖ ≤ B) :
    ‖MvPolynomial.aeval s A‖ ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine norm_sum_le _ _ hB fun I _ => ?_
  rw [norm_mul, norm_prod]
  have h1 : ∏ i, ‖s i ^ I i‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hs i)
  calc ‖algebraMap K Kb (A.coeff I)‖ * ∏ i, ‖s i ^ I i‖ ≤ B * 1 := by
        gcongr
        · exact hA I
    _ = B := mul_one B

theorem aeval_mem {e : ℕ} (K : Subfield Kb) (s : Fin e → Kb) (A : MvPolynomial (Fin e) K) :
    MvPolynomial.aeval s A ∈ (K ⊔ Subfield.closure (Set.range s) : Subfield Kb) := by
  rw [sup_closure_range]
  have hmem : MvPolynomial.aeval s A ∈ Algebra.adjoin K (Set.range s) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨A, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin K _ hmem

theorem closure_eq_baseField {e : ℕ} (K'' Kc : Subfield Kb) (s : Fin e → Kb) (θ₁ : Kb)
    (hKc : (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb))
    (hcl : IsClosed ((Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) : Set Kb)) :
    ((Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) : Set Kb) =
      closure ((K'' ⊔ Subfield.closure (insert θ₁ (Set.range s)) : Subfield Kb) : Set Kb) := by
  set L := (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb)
  set F := (K'' ⊔ Subfield.closure (insert θ₁ (Set.range s)) : Subfield Kb)
  have hLF : L ≤ F := sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) _
  have hθF : θ₁ ∈ F :=
    (le_sup_right : Subfield.closure _ ≤ F) (Subfield.subset_closure (Set.mem_insert _ _))
  have hLKc : L ≤ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure hx
  apply le_antisymm
  · show (Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) ≤ F.topologicalClosure
    refine sup_le (fun x hx => ?_) (Subfield.closure_le.2 (Set.singleton_subset_iff.2
      (F.le_topologicalClosure hθF)))
    rw [← SetLike.mem_coe, hKc] at hx
    exact closure_mono (fun y hy => hLF hy) hx
  · refine closure_minimal (fun x hx => ?_) hcl
    have hFK : F ≤ Kc ⊔ Subfield.closure {θ₁} := by
      refine sup_le (fun y hy => mem_sup_of_mem Kc θ₁ (hLKc ((le_sup_left : K'' ≤ L) hy)))
        (Subfield.closure_le.2 fun y hy => ?_)
      rcases hy with rfl | ⟨i, rfl⟩
      · exact mem_sup_self Kc _
      · exact mem_sup_of_mem Kc θ₁ (hLKc ((le_sup_right : Subfield.closure _ ≤ L)
          (Subfield.subset_closure ⟨i, rfl⟩)))
    exact hFK hx

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
