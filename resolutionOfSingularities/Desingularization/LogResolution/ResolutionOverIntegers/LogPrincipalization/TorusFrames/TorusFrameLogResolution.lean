import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorCongr
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace MonomialIdealPow

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isCentredAt_of_dominates {w : LocalSeminorm Λ K} {R R' : Subalgebra Λ K} (hc : w.IsCentredAt R) (hd : Dominates R R') :
    w.IsCentredAt R' := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    have hn : f ∈ nonUnitsIn R' := ⟨hf, h⟩
    exact (hd.2 hn).2 hu

theorem spanIn_pow_subset_of_mem {R : Subalgebra Λ K} {x y : K} (h : x ∈ spanIn R {y}) (n : ℕ) :
    spanIn R {x ^ n} ⊆ spanIn R {y ^ n} := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  apply CoherentIdeal.spanIn_subset_spanIn_of_subset
  rw [Set.singleton_subset_iff, ← ha]
  show ((a : K) * y) ^ n ∈ spanIn R {y ^ n}
  rw [mul_pow]
  exact CoherentIdeal.mul_mem_spanIn (pow_mem a.2 n) (CoherentIdeal.subset_spanIn R _ rfl)

theorem spanIn_pow_eq_of_spanIn_eq {R : Subalgebra Λ K} {x y : K} (h : spanIn R {x} = spanIn R {y}) (n : ℕ) :
    spanIn R {x ^ n} = spanIn R {y ^ n} := by
  apply Set.Subset.antisymm
  · exact spanIn_pow_subset_of_mem (h ▸ CoherentIdeal.subset_spanIn R _ rfl) n
  · exact spanIn_pow_subset_of_mem (h.symm ▸ CoherentIdeal.subset_spanIn R _ rfl) n

theorem mem_boundaryMonoid_of_eq_spanIn_pow {π : IdealSheaf Λ K} {R : Subalgebra Λ K} {T : K} {r₀ : ℕ} (hr : 0 < r₀) (hT : T ∈ R) (hT0 : T ≠ 0)
    (e : π R = spanIn R {T ^ r₀}) : T ∈ boundaryMonoid π R ∧ T ^ r₀ ∈ boundaryMonoid π R := by
  have hsub : spanIn R {T ^ r₀} ⊆ (R : Set K) :=
    CoherentIdeal.spanIn_subset_of_subset (Set.singleton_subset_iff.2 (pow_mem hT r₀))
  obtain ⟨k, rfl⟩ : ∃ k, r₀ = k + 1 := ⟨r₀ - 1, by omega⟩
  have hTT : spanIn R {T ^ (k + 1)} ⊆ spanIn R {T} := by
    apply CoherentIdeal.spanIn_subset_spanIn_of_subset
    rw [Set.singleton_subset_iff, pow_succ]
    exact CoherentIdeal.mul_mem_spanIn (pow_mem hT k) (CoherentIdeal.subset_spanIn R _ rfl)
  refine ⟨⟨hT, hT0, ?_⟩, ⟨pow_mem hT _, pow_ne_zero _ hT0, ?_⟩⟩
  · intro x hx
    rw [e] at hx
    exact ⟨hsub hx, 1, by rw [pow_one]; exact hTT hx⟩
  · intro x hx
    rw [e] at hx
    exact ⟨hsub hx, 1, by rw [pow_one]; exact hx⟩

theorem isMonomialIdealAt_of_eq_spanIn_pow {π : IdealSheaf Λ K} {R : Subalgebra Λ K} {T : K} {r₀ : ℕ} (hr : 0 < r₀) (hT : T ∈ R) (hT0 : T ≠ 0)
    (e : π R = spanIn R {T ^ r₀}) : IsMonomialIdealAt π π R := by
  unfold IsMonomialIdealAt
  have hm := (mem_boundaryMonoid_of_eq_spanIn_pow hr hT hT0 e).2
  rw [e]
  apply Set.Subset.antisymm
  · apply CoherentIdeal.spanIn_subset_spanIn_of_subset
    rw [Set.singleton_subset_iff]
    exact CoherentIdeal.subset_spanIn R _ ⟨CoherentIdeal.subset_spanIn R _ rfl, hm⟩
  · exact CoherentIdeal.spanIn_subset_spanIn_of_subset (fun x hx => hx.1)

end

end MonomialIdealPow

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
