import Desingularization.SemistableReduction.InitialFrames.PrimitiveElementRelations
universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
open Polynomial

section
variable {P : Type u} [Field P]

theorem exists_eval_eq_sum_pow_of_natDegree_eq (F : Subfield P) (h q : P[X]) (hm : h.Monic) (hh : ∀ i, h.coeff i ∈ F)
    (hq : ∀ i, q.coeff i ∈ F) (t : P) (ht : h.eval t = 0) (D : ℕ) (hD : h.natDegree = D) :
    ∃ e : Fin D → P, (∀ r, e r ∈ F) ∧ q.eval t = ∑ r, e r * t ^ (r : ℕ) := by
  subst hD
  exact exists_eval_eq_sum_pow_lt_natDegree F h q hm hh hq t ht

theorem exists_finite_separable_linearIndependent_over_compositum [IsAlgClosed P] (p : ℕ) [Fact p.Prime] [CharP P p] (B K' L : Subfield P)
    (hBK : B ≤ K') {m : ℕ} (y : Fin m → P) (hyL : ∀ l, y l ∈ L)
    (hyK : AlgebraicIndependent K' y) (S : Finset P) (hSL : ∀ s ∈ S, s ∈ L)
    (hS : ∀ x ∈ L, x ∈ Subfield.closure ((B : Set P) ∪ Set.range y ∪ (S : Set P)))
    (hsep : ∀ x ∈ L, ∃ f : P[X], f.Separable ∧
      (∀ i, f.coeff i ∈ Subfield.closure ((B : Set P) ∪ Set.range y)) ∧ f.eval x = 0) :
    ∃ E : IntermediateField B P, FiniteDimensional B E ∧ Algebra.IsSeparable B E ∧
      E ≤ separableClosure B P ∧
      ∀ {q : ℕ} (β : Fin q → P), (∀ i, β i ∈ L) →
        (∀ c : Fin q → P, (∀ i, c i ∈ E) → ∑ i, c i * β i = 0 → ∀ i, c i = 0) →
        ∀ c : Fin q → P, (∀ i, c i ∈ Subfield.closure ((algebraicClosure B P : Set P) ∪ K')) →
          ∑ i, c i * β i = 0 → ∀ i, c i = 0 := by
  classical
  let Fy : IntermediateField B P := IntermediateField.adjoin B (Set.range y)
  have hFy : Subfield.closure ((B : Set P) ∪ Set.range y) = Fy.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, range_algebraMap_subfield]
  have hsepFy : ∀ x ∈ L, IsSeparable Fy x := by
    intro x hx
    obtain ⟨f, hfs, hfc, hfx⟩ := hsep x hx
    exact isSeparable_of_separable_eval_eq_zero f hfs (fun i => by
      rw [range_algebraMap_intermediateField]
      have := hfc i
      rw [hFy] at this
      exact this) hfx
  let FS : IntermediateField Fy P := IntermediateField.adjoin Fy (S : Set P)
  have : FiniteDimensional Fy FS :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (hsepFy s (hSL s hs)).isIntegral
  have : Algebra.IsSeparable Fy FS :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2 fun s hs => hsepFy s (hSL s hs)
  obtain ⟨ϑ, -, hϑsep, hϑrep⟩ := exists_primitive_element_aeval Fy FS
  have hLFS : ∀ x ∈ L, x ∈ FS := by
    intro x hx
    have : Subfield.closure ((B : Set P) ∪ Set.range y ∪ (S : Set P)) ≤ FS.toSubfield := by
      rw [Subfield.closure_le]
      rintro z ((hz | ⟨l, rfl⟩) | hz)
      · exact FS.algebraMap_mem ⟨z, Fy.algebraMap_mem ⟨z, hz⟩⟩
      · exact FS.algebraMap_mem ⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
      · exact IntermediateField.subset_adjoin _ _ hz
    exact this (hS x hx)
  have hFyGs : Fy ≤ adjoinSeparableClosure B y :=
    IntermediateField.adjoin_le_iff.2 fun z hz => IntermediateField.subset_adjoin _ _ (Or.inr hz)
  have hϑGs : IsSeparable (adjoinSeparableClosure B y) ϑ := by
    obtain ⟨f, -, hfs, hfc, hfx⟩ := exists_monic_separable_eval_eq_zero_of_isSeparable hϑsep
    refine isSeparable_of_separable_eval_eq_zero f hfs (fun i => ?_) hfx
    rw [range_algebraMap_intermediateField]
    have := hfc i
    rw [range_algebraMap_intermediateField] at this
    exact hFyGs this
  have hC := minpoly_coeff_mem_adjoinSeparableClosure p B y ϑ hϑGs
  choose T hT hcT using fun i => IntermediateField.exists_finset_of_mem_adjoin (hC i)
  let D := (minpoly (adjoinAlgebraicClosure B y) ϑ).natDegree
  let Θ : Finset P := (Finset.range (D + 1)).biUnion fun i =>
    (T i).filter fun z => z ∈ separableClosure B P
  let E : IntermediateField B P := IntermediateField.adjoin B (Θ : Set P)
  have hΘs : ∀ z ∈ Θ, z ∈ separableClosure B P := by
    intro z hz
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
    exact (Finset.mem_filter.1 hi).2
  have hEs : E ≤ separableClosure B P := IntermediateField.adjoin_le_iff.2 fun z hz => hΘs z hz
  have hEa : E ≤ algebraicClosure B P := fun z hz =>
    mem_algebraicClosure_iff.2 (mem_separableClosure_iff.1 (hEs hz)).isIntegral.isAlgebraic
  refine ⟨E, IntermediateField.finiteDimensional_adjoin fun z hz =>
      (mem_separableClosure_iff.1 (hΘs z hz)).isIntegral,
    (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).2 fun z hz =>
      mem_separableClosure_iff.1 (hΘs z hz), hEs, ?_⟩
  let Ey : IntermediateField E P := IntermediateField.adjoin E (Set.range y)
  have hcoefEy : ∀ i, ((minpoly (adjoinAlgebraicClosure B y) ϑ).coeff i : P) ∈ Ey := by
    intro i
    by_cases hi : i ≤ D
    · have hle' : ∀ z ∈ (T i : Set P), z ∈ Ey := by
        intro z hz
        rcases hT i hz with hz' | ⟨l, rfl⟩
        · have hzΘ : z ∈ Θ := Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi),
            Finset.mem_filter.2 ⟨hz, hz'⟩⟩
          have hzE : z ∈ E := IntermediateField.subset_adjoin _ _ hzΘ
          have := Ey.algebraMap_mem (⟨z, hzE⟩ : E)
          exact this
        · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
      have hle : IntermediateField.adjoin B (T i : Set P) ≤ Ey.restrictScalars B :=
        IntermediateField.adjoin_le_iff.2 fun z hz =>
          (IntermediateField.mem_restrictScalars _).2 (hle' z hz)
      exact (IntermediateField.mem_restrictScalars _).1 (hle (hcT i))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
      exact Ey.zero_mem
  have hFyEy : ∀ z ∈ Fy, z ∈ Ey := by
    have : Fy.toSubfield ≤ Ey.toSubfield := by
      rw [← hFy, Subfield.closure_le]
      rintro z (hz | ⟨l, rfl⟩)
      · exact Ey.algebraMap_mem ⟨z, E.algebraMap_mem ⟨z, hz⟩⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    exact fun z hz => this hz
  have hint : IsIntegral (adjoinAlgebraicClosure B y) ϑ := hϑGs.isIntegral.tower_top
  have hrep : ∀ x ∈ L, ∃ e : Fin D → P, (∀ r, e r ∈ Ey) ∧ x = ∑ r, e r * ϑ ^ (r : ℕ) := by
    intro x hx
    obtain ⟨qF, hq⟩ := hϑrep x (hLFS x hx)
    obtain ⟨e, he, hqe⟩ := exists_eval_eq_sum_pow_of_natDegree_eq Ey.toSubfield ((minpoly (adjoinAlgebraicClosure B y) ϑ).map (algebraMap (adjoinAlgebraicClosure B y) P))
      (qF.map (algebraMap Fy P)) ((minpoly.monic hint).map _)
      (fun i => by rw [coeff_map]; exact hcoefEy i)
      (fun i => by rw [coeff_map]; exact hFyEy _ (SetLike.coe_mem _)) ϑ
      (by rw [eval_map, ← aeval_def, minpoly.aeval]) D ((minpoly.monic hint).natDegree_map _)
    refine ⟨e, he, ?_⟩
    rw [hq, aeval_def, eval₂_eq_eval_map, hqe]
  have hya : AlgebraicIndependent (algebraicClosure B P) y :=
    (algebraicIndependent_of_algebraMap_mem_range y K' B (fun b => ⟨⟨b, hBK b.2⟩, rfl⟩) hyK).extendScalars _
  intro q β hβL hβE c hc hsum
  have hA := eq_zero_of_sum_mul_eq_zero_over_algebraicClosure (q := q) B y E hEa hya (adjoinAlgebraicClosure B y).toSubfield
    (fun z hz => IntermediateField.subset_adjoin _ _ hz)
    (fun z hz => by
      have : Ey.toSubfield ≤ (adjoinAlgebraicClosure B y).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro w (⟨w, rfl⟩ | ⟨l, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ (hEa w.2)
        · exact (adjoinAlgebraicClosure B y).algebraMap_mem
            ⟨y l, IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)⟩
      exact this hz)
    ϑ D (fun c hc => eq_zero_of_sum_mul_pow_lt_minpoly_natDegree (adjoinAlgebraicClosure B y) ϑ hint c fun r => by rw [range_algebraMap_intermediateField]; exact hc r)
  exact eq_zero_of_sum_mul_eq_zero_over_compositum B K' L hBK y hyL hyK
    (fun x hx => by
      obtain ⟨f, hfs, hfc, hfx⟩ := hsep x hx
      exact ⟨f, hfs.ne_zero, hfc, hfx⟩) β hβL
    (hA β (fun i => hrep (β i) (hβL i)) hβE) c hc hsum

end
end Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
