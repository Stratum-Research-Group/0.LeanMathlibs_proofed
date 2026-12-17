import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Topology.Compactness.Compact
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.UniformIndexOnCovers
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.exists_uniform_index_of_open_cover {L : Type*} [TopologicalSpace L] [CompactSpace L] (U : ℕ → Set L)
    (hU : ∀ M, IsOpen (U M)) (hcov : ∀ ℓ, ∃ M, ℓ ∈ U M) : ∃ h : ℕ, ∀ ℓ, ∃ M ≤ h, ℓ ∈ U M := by
  have huniv : (Set.univ : Set L) ⊆ ⋃ M, U M := fun ℓ _ => Set.mem_iUnion.2 (hcov ℓ)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU huniv
  refine ⟨s.sup id, fun ℓ => ?_⟩
  have hmem := hs (Set.mem_univ ℓ)
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨M, hM, hℓ⟩ := hmem
  exact ⟨M, Finset.le_sup (f := id) hM, hℓ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.pow_le_pow_of_lt_one_of_le {t : NNReal} (ht : t < 1) {M h : ℕ} (hMh : M ≤ h) : t ^ h ≤ t ^ M :=
  pow_le_pow_of_le_one (by positivity) ht.le hMh

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.exists_pow_lt {t ψ : NNReal} (ht : t < 1) (hψ : 0 < ψ) : ∃ M : ℕ, t ^ M < ψ := by
  have hlim := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ht
  have hev := hlim.eventually (gt_mem_nhds hψ)
  obtain ⟨M, hM⟩ := hev.exists
  exact ⟨M, hM⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.UniformIndexOnCovers
