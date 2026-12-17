import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AbhyankarGaussValuation
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AbhyankarIndependence

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem restrict_apply (K : IntermediateField k Ω) (a : K) : restrict w K a = w (a : Ω) := rfl

theorem aeval_coe {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) (P : MvPolynomial (Fin m) k) :
    aeval (fun i => (W i : Ω)) P = ((aeval W P : K) : Ω) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq, AddMemClass.coe_add]
  | mul_X p n hp => simp only [map_mul, aeval_X, hp, MulMemClass.coe_mul]

theorem valuationIndependent_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (x : Fin m → K) :
    IsValueIndependent k (restrict w K) x ↔ IsValueIndependent k w (fun i => (x i : Ω)) := by
  simp only [IsValueIndependent, Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent, restrict_apply, ne_eq, ZeroMemClass.coe_eq_zero,
    Valuation.comap_apply] <;> rfl

theorem residuallyIndependent_restrict_iff {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) :
    IsResidueAlgIndependent k (restrict w K) W ↔ IsResidueAlgIndependent k w (fun i => (W i : Ω)) := by
  simp only [IsResidueAlgIndependent, Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent, restrict_apply, aeval_coe, Valuation.comap_apply] <;> rfl

theorem finite_trdeg (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ n : ℕ, Algebra.trdeg k K = n :=
  Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)

theorem sum_le_trdeg {K : IntermediateField k Ω} {n : ℕ} (hn : Algebra.trdeg k K = n) {m m' : ℕ}
    {x : Fin m → K} {W : Fin m' → K} (hx : IsValueIndependent k (restrict w K) x) (hW : IsResidueAlgIndependent k (restrict w K) W) :
    m + m' ≤ n := by
  have h := (algebraicIndependent hx hW).lift_cardinalMk_le_trdeg
  rw [hn] at h
  simp at h
  exact_mod_cast h

theorem bddAbove (hw : trivialValuation k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    BddAbove {m | ∃ x : Fin m → K, IsValueIndependent k (restrict w K) x} ∧
    BddAbove {m | ∃ W : Fin m → K, IsResidueAlgIndependent k (restrict w K) W} := by
  obtain ⟨n, hn⟩ := finite_trdeg K
  refine ⟨⟨n, fun m ⟨x, hx⟩ => ?_⟩, ⟨n, fun m ⟨W, hW⟩ => ?_⟩⟩
  · have := sum_le_trdeg hn hx (residuallyIndependent_zero (fun i => i.elim0)); omega
  · have := sum_le_trdeg hn (valuationIndependent_zero (fun i => i.elim0)) hW; omega

theorem exists_valuationIndependent_base (hw : trivialValuation k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ x : Fin (rationalRank k (restrict w K)) → K, IsValueIndependent k (restrict w K) x := by
  have hne : ({m | ∃ x : Fin m → K, IsValueIndependent k (restrict w K) x} : Set ℕ).Nonempty :=
    ⟨0, fun i => i.elim0, valuationIndependent_zero _⟩
  exact Nat.sSup_mem hne (bddAbove hw K).1

theorem exists_residuallyIndependent_base (hw : trivialValuation k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ W : Fin (residueTranscendenceDegree k (restrict w K)) → K, IsResidueAlgIndependent k (restrict w K) W := by
  have hne : ({m | ∃ W : Fin m → K, IsResidueAlgIndependent k (restrict w K) W} : Set ℕ).Nonempty :=
    ⟨0, fun i => i.elim0, residuallyIndependent_zero _⟩
  exact Nat.sSup_mem hne (bddAbove hw K).2

theorem exists_valuationIndependent (hw : trivialValuation k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ x : Fin (rationalRank k (restrict w K)) → Ω, (∀ i, x i ∈ K) ∧ IsValueIndependent k w x := by
  obtain ⟨x, hx⟩ := exists_valuationIndependent_base hw K
  exact ⟨fun i => (x i : Ω), fun i => (x i).2, (valuationIndependent_restrict_iff x).1 hx⟩

theorem exists_residuallyIndependent (hw : trivialValuation k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ W : Fin (residueTranscendenceDegree k (restrict w K)) → Ω, (∀ i, W i ∈ K) ∧ IsResidueAlgIndependent k w W := by
  obtain ⟨W, hW⟩ := exists_residuallyIndependent_base hw K
  exact ⟨fun i => (W i : Ω), fun i => (W i).2, (residuallyIndependent_restrict_iff W).1 hW⟩

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AbhyankarIndependence

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AbhyankarIndependence

theorem ratRank_add_trdeg_le_trdeg {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : trivialValuation k Ω w) : LocalUniformization.IsAbhyankar k Ω w := by
  intro K hK _
  obtain ⟨n, hn⟩ := finite_trdeg K
  obtain ⟨x, hx⟩ := exists_valuationIndependent_base hw K
  obtain ⟨W, hW⟩ := exists_residuallyIndependent_base hw K
  refine ⟨(bddAbove hw K).1, (bddAbove hw K).2, ?_⟩
  rw [hn]
  exact_mod_cast sum_le_trdeg hn hx hW

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
