import Desingularization.SemistableReduction.SncBlowups.StratumClosureIdealStability
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StratumLogCoordinates
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isStrictlyStable_closureIdeal_of_isGenericPointOfStratum (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {N : ℕ} {E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K} (hP : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsSncOffLocus A φ E) {ξ : Subalgebra k A.K} {r : ℕ}
    (hξ : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r) (hr : 0 < r) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) ∧ A.IsStable (closureIdeal ξ) := by
  obtain ⟨C, β, hsnc, hc, hCr, hE, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_logCoordinates_of_isGenericPointOfStratum hB hV hI hS A hP hξ
  have hξX := hξ.1
  have hξE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hξX
  have hξl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE
  obtain ⟨-, s2, -, -, -, s6, -, s8, s9, -⟩ := hSt A
  have hJs : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i)))) :=
    s6 C.r _ (fun i => (s2 _ (hP.st (β i))).2.2)
  have heN : ∀ i, (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ := (hS.mem C hξE hsnc).1
  have hU : (⋃ i, radicalIdeal (E (β i)) ξ) ⊆ Desingularization.LogRegularModels.nonUnits ξ := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hxξ, n, hn⟩ := hi
    rw [hE i] at hn
    exact mem_nonUnits_of_pow_mem hxξ (spanIn_subset_nonUnits hB hξl (spanIn_subset_nonUnits hB hξl (by rintro _ rfl; exact heN i)) hn)
  have hJξ : sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ ⊆ Desingularization.LogRegularModels.nonUnits ξ := spanIn_subset_nonUnits hB hξl hU
  have hrad : Desingularization.LogRegularModels.radical ξ (sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ) = Desingularization.LogRegularModels.nonUnits ξ := by
    ext x; constructor
    · rintro ⟨hx, n, hn⟩; exact mem_nonUnits_of_pow_mem hx (spanIn_subset_nonUnits hB hξl hJξ hn)
    · intro hx
      have hxξ := hx.1
      rw [nonUnits_eq_spanIn_of_numFreeParams_eq_zero hS C hξE hsnc hc] at hx
      have hxs : x ∈ sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ := by
        refine (Submodule.span_mono ?_ : Submodule.span ξ _ ≤ Submodule.span ξ _) hx
        rintro _ ⟨i, rfl⟩
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        show (C.e i : A.K) ∈ Desingularization.LogRegularModels.radical ξ (E (β i) ξ)
        rw [hE i]; exact ⟨(heN i).1, 1, by rw [pow_one]; exact mem_spanIn_of_mem (mem_spanIn_of_mem rfl)⟩
      exact ⟨hxξ, 1, by rw [pow_one]; exact mem_spanIn_of_mem hxs⟩
  have hsst := s8 ξ hξX _ hJs (fun x hx => (hJξ hx).1) hrad
  refine ⟨hsst, s9 ξ hξX hsst fun h1 => ?_⟩
  exact (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.boundaryIdeal_subset_nonUnits hB hV hI hS A hξX C hsnc ⟨0, by omega⟩ h1).2 (isUnitIn_one ξ)
end
end Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
