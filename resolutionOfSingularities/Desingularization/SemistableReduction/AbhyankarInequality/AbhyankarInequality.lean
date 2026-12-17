import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.AbhyankarIndependence
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependence

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem restrict_apply (K : IntermediateField k Ω) (a : K) : Desingularization.restrict w K a = w (a : Ω) := rfl

theorem aeval_coe {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) (P : MvPolynomial (Fin m) k) :
    aeval (fun i => (W i : Ω)) P = ((aeval W P : K) : Ω) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq, AddMemClass.coe_add]
  | mul_X p n hp => simp only [map_mul, aeval_X, hp, MulMemClass.coe_mul]

theorem multiplicativelyIndependentValues_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (x : Fin m → K) :
    Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x ↔ Desingularization.MultiplicativelyIndependentValues w (fun i => (x i : Ω)) := by
  simp only [Desingularization.MultiplicativelyIndependentValues, restrict_apply, ne_eq, ZeroMemClass.coe_eq_zero]

theorem algebraicIndependentResidues_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) :
    Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W ↔ Desingularization.AlgebraicIndependentResidues k w (fun i => (W i : Ω)) := by
  simp only [Desingularization.AlgebraicIndependentResidues, restrict_apply, aeval_coe]

theorem restrict_algebraMap_eq_one (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω) :
    ∀ c : k, c ≠ 0 → Desingularization.restrict w K (algebraMap k K c) = 1 := fun c hc => by
  show w (algebraMap K Ω (algebraMap k K c)) = 1
  rw [← IsScalarTower.algebraMap_apply k K Ω]; exact hw c hc

theorem exists_trdeg_eq_nat (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ n : ℕ, Algebra.trdeg k K = n :=
  Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)

theorem add_le_trdeg_of_independent {K : IntermediateField k Ω} {n : ℕ} (hn : Algebra.trdeg k K = n) {m m' : ℕ}
    {x : Fin m → K} {W : Fin m' → K} (hx : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x) (hW : Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W) :
    m + m' ≤ n := by
  have h := (algebraicIndependent_sumElim hx hW).lift_cardinalMk_le_trdeg
  rw [hn] at h
  simp at h
  exact_mod_cast h

theorem bddAbove_card_independentValues_and_residues (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    BddAbove {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} ∧
    BddAbove {m | ∃ W : Fin m → K, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W} := by
  obtain ⟨n, hn⟩ := exists_trdeg_eq_nat K
  refine ⟨⟨n, fun m ⟨x, hx⟩ => ?_⟩, ⟨n, fun m ⟨W, hW⟩ => ?_⟩⟩
  · have := add_le_trdeg_of_independent hn hx (algebraicIndependentResidues_zero (restrict_algebraMap_eq_one hw K) (fun i => i.elim0)); omega
  · have := add_le_trdeg_of_independent hn (multiplicativelyIndependentValues_zero (fun i => i.elim0)) hW; omega

theorem exists_multiplicativelyIndependentValues_restrict (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ x : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x := by
  have hne : ({m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} : Set ℕ).Nonempty :=
    ⟨0, fun i => i.elim0, multiplicativelyIndependentValues_zero _⟩
  exact Nat.sSup_mem hne (bddAbove_card_independentValues_and_residues hw K).1

theorem exists_algebraicIndependentResidues_restrict (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ W : Fin (Desingularization.residueTrdeg k (Desingularization.restrict w K)) → K, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W := by
  have hne : ({m | ∃ W : Fin m → K, Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) W} : Set ℕ).Nonempty :=
    ⟨0, fun i => i.elim0, algebraicIndependentResidues_zero (restrict_algebraMap_eq_one hw K) _⟩
  exact Nat.sSup_mem hne (bddAbove_card_independentValues_and_residues hw K).2

theorem exists_multiplicativelyIndependentValues_of_mem (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ x : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω, (∀ i, x i ∈ K) ∧ Desingularization.MultiplicativelyIndependentValues w x := by
  obtain ⟨x, hx⟩ := exists_multiplicativelyIndependentValues_restrict hw K
  exact ⟨fun i => (x i : Ω), fun i => (x i).2, (multiplicativelyIndependentValues_restrict_iff x).1 hx⟩

theorem exists_algebraicIndependentResidues_of_mem (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ W : Fin (Desingularization.residueTrdeg k (Desingularization.restrict w K)) → Ω, (∀ i, W i ∈ K) ∧ Desingularization.AlgebraicIndependentResidues k w W := by
  obtain ⟨W, hW⟩ := exists_algebraicIndependentResidues_restrict hw K
  exact ⟨fun i => (W i : Ω), fun i => (W i).2, (algebraicIndependentResidues_restrict_iff W).1 hW⟩

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependence

namespace Desingularization.SemistableReduction.ImmediateExtensions
open Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependence

theorem abhyankarInequality_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsTrivialOnBase k Ω w) : LocalMonomialization.AbhyankarInequality k Ω w := by
  intro K hK _
  obtain ⟨n, hn⟩ := exists_trdeg_eq_nat K
  obtain ⟨x, hx⟩ := exists_multiplicativelyIndependentValues_restrict hw K
  obtain ⟨W, hW⟩ := exists_algebraicIndependentResidues_restrict hw K
  refine ⟨(bddAbove_card_independentValues_and_residues hw K).1, (bddAbove_card_independentValues_and_residues hw K).2, ?_⟩
  rw [hn]
  exact_mod_cast add_le_trdeg_of_independent hn hx hW

end Desingularization.SemistableReduction.ImmediateExtensions
