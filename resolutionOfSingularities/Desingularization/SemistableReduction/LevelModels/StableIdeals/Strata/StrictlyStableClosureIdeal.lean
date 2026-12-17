import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.StratumLogCoordinates
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SncBoundaryStrata
open scoped BigOperators
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals hiding InvariantOpenClosureStable
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem isStrictlyStable_closureIdeal_of_isStratumGenericPoint (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (hSt : StrictStabilityProperties k) (A : UniformizerFrame k)
    {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {N : ℕ} {E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K} (hP : SncBoundaryOffZeroLocus A φ E) {ξ : Subalgebra k A.K} {r : ℕ}
    (hξ : IsStratumGenericPoint A φ ξ r) (hr : 0 < r) : IsStrictlyStable A.c (closureIdeal ξ) ∧ A.IsStableIdeal (closureIdeal ξ) := by
  obtain ⟨C, β, hsnc, hc, hCr, hE, -⟩ := exists_isSncLogCoord_of_isStratumGenericPoint hB hV hI hS A hP hξ
  have hξX := hξ.1
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hξl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE
  obtain ⟨-, s2, -, -, -, s6, -, s8, s9, -⟩ := hSt A
  have hJs : IsStrictlyStable A.c (sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i)))) :=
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
      rw [nonUnits_eq_spanIn_monomialBase hS C hξE hsnc hc] at hx
      have hxs : x ∈ sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ := by
        refine (Submodule.span_mono ?_ : Submodule.span ξ _ ≤ Submodule.span ξ _) hx
        rintro _ ⟨i, rfl⟩
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        show (C.e i : A.K) ∈ Desingularization.LogRegularModels.radical ξ (E (β i) ξ)
        rw [hE i]; exact ⟨(heN i).1, 1, by rw [pow_one]; exact mem_spanIn_of_mem (mem_spanIn_of_mem rfl)⟩
      exact ⟨hxξ, 1, by rw [pow_one]; exact mem_spanIn_of_mem hxs⟩
  have hsst := s8 ξ hξX _ hJs (fun x hx => (hJξ hx).1) hrad
  refine ⟨hsst, s9 ξ hξX hsst fun h1 => ?_⟩
  exact (boundaryIdeal_subset_nonUnits hB hV hI hS A hξX C hsnc ⟨0, by omega⟩ h1).2 (isUnitIn_one ξ)
end
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
