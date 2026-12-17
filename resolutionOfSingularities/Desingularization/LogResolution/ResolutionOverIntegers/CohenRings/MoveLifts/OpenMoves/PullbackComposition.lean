import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.EtaleCoordsCongruence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 

universe u

namespace DominationPullback

variable {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV]

theorem dominates_trans {R R1 R2 : Subalgebra Λ KV} (h1 : Dominates R R1) (h2 : Dominates R1 R2) :
    Dominates R R2 :=
  ⟨le_trans h2.1 h1.1, Set.Subset.trans h2.2 h1.2⟩

theorem dominates_refl (R : Subalgebra Λ KV) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem spanIn_subset_spanIn {R R1 : Subalgebra Λ KV} (hle : R1 ≤ R) {S1 S : Set KV} (hS : S1 ⊆ S) :
    spanIn R1 S1 ⊆ spanIn R S := by
  intro g hg
  unfold spanIn at hg ⊢
  rw [SetLike.mem_coe] at hg ⊢
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (hS hx)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : KV), hle r.2⟩ : R) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

end DominationPullback

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.DominationPullback in
theorem pullbackPullbackEq : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.PullbackPullbackEq := by
  intro Λ KV _ _ _ X V π R hR
  apply Set.Subset.antisymm
  · intro f hf
    unfold pullback spanIn at hf
    rw [SetLike.mem_coe] at hf
    refine (Submodule.span_le.mpr ?_) hf
    rintro g ⟨R1, _, hd, hg⟩
    refine spanIn_subset_spanIn hd.1 ?_ hg
    rintro h ⟨R2, hR2, hd2, hh⟩
    exact ⟨R2, hR2, dominates_trans hd hd2, hh⟩
  · intro f hf
    unfold pullback spanIn
    rw [SetLike.mem_coe]
    exact Submodule.subset_span (s := {g | ∃ R1 ∈ V, Dominates R R1 ∧ g ∈ pullback X π R1}) ⟨R, hR, dominates_refl R, hf⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
