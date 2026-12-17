import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.StrataFiniteness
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

theorem closureIdeal_eq_spanIn_monomialBase_of_le (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : UniformizerFrame k) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (hsnc : IsSncLogCoord C) {ξ : Subalgebra k A.K} (hξX : ξ ∈ A.space)
    (C2 : Desingularization.LogRegularModels.LogCoordinates ξ (A.F.π ξ)) (hsnc2 : IsSncLogCoord C2) (hc2 : C2.c = 0) (hRξ : R ≤ ξ) (s : Finset (Fin C.r))
    (hs : ∀ i, i ∈ s ↔ (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ) :
    ∃ f : Fin C2.r ≃ {i // i ∈ s},
      (∀ j, Desingularization.LogRegularModels.spanIn ξ {(C2.e j : A.K)} = Desingularization.LogRegularModels.spanIn ξ {(C.e (f j).1 : A.K)}) ∧
      closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : A.K)) '' (s : Set (Fin C.r))) := by
  classical
  have hξR : ξ ∈ Desingularization.LogRegularModels.spec R := (hV.gen A.F.var hR).2 ⟨hξX, hRξ⟩
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξR).1
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hgn : ∀ i : {i // i ∈ s}, (C.e i.1 : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ := fun i => (hs i.1).1 i.2
  obtain ⟨Z, hc1, -⟩ := exists_boundaryComponents_mem_spec hS C hRE hsnc hB hξR (fun i : {i // i ∈ s} => i.1)
    Subtype.val_injective hgn
  obtain ⟨Z2, hc2', -⟩ := exists_boundaryComponents_mem_spec hS C2 hξE hsnc2 hB (hB.self hξl) id Function.injective_id
    (fun j => (hS.mem C2 hξE hsnc2).1 j)
  have he2 : ∀ j, (C2.e j : A.K) ∈ ξ := fun j => ((hS.mem C2 hξE hsnc2).1 j).1
  have he : ∀ i, (C.e i : A.K) ∈ R := monomialBase_mem hS C hRE hsnc
  have hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ →
      ((∏ i, (C.e i : A.K)) ∈ Desingularization.LogRegularModels.nonUnits ζ ↔ (∏ j, (C2.e j : A.K)) ∈ Desingularization.LogRegularModels.nonUnits ζ) := by
    intro ζ hζ hξζ
    rw [prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hR hξR C hsnc hζ hξζ,
      prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hξX (hB.self hξl) C2 hsnc2 hζ hξζ]
  have h1 : ∀ j, ∃ i : {i // i ∈ s}, (C.e i.1 : A.K) ∈ Desingularization.LogRegularModels.nonUnits (Z2 j) := by
    intro j
    have hp2 := prod_mem_nonUnits (fun j' => (C2.e j' : A.K)) (fun j' => hc2'.le j (he2 j')) j (hc2'.non j)
    have hp1 := (hbnd _ (hc2'.loc j) (hc2'.le j)).2 hp2
    obtain ⟨i, hi⟩ := exists_mem_nonUnits_of_prod_mem _ (fun i => hc2'.le j (hRξ (he i))) hp1
    exact ⟨⟨i, (hs i).2 (mem_nonUnits_of_le (hc2'.le j) (hRξ (he i)) hi)⟩, hi⟩
  have h2 : ∀ i : {i // i ∈ s}, ∃ j, (C2.e j : A.K) ∈ Desingularization.LogRegularModels.nonUnits (Z i) := by
    intro i
    have hp1 := prod_mem_nonUnits (fun i' => (C.e i' : A.K)) (fun i' => hc1.le i (hRξ (he i'))) i.1 (hc1.non i)
    have hp2 := (hbnd _ (hc1.loc i) (hc1.le i)).1 hp1
    exact exists_mem_nonUnits_of_prod_mem _ (fun j => hc1.le i (he2 j)) hp2
  obtain ⟨f, hf⟩ := exists_equiv_spanIn_eq_of_boundaryComponents hB hc1 hc2' h1 h2
  refine ⟨f, hf, ?_⟩
  obtain ⟨ξs, hξs, hcls, -, -⟩ := exists_face_mem_spec hS C hRE hsnc s
  have hRs : R ≤ ξs := (hB.spec_iff.1 hξs).2.1
  have hsl : IsLocalSubalgebra ξs := (hB.spec_iff.1 hξs).1
  have hle : ξ ≤ ξs := le_of_forall_mem_nonUnits hB hξR hξs fun x hx hn => by
    have hxc : x ∈ closureIdeal ξs R := (mem_closureIdeal_iff hRs).2 ⟨hx, hn⟩
    rw [hcls] at hxc
    refine spanIn_subset_nonUnits hB hξl ?_ (spanIn_subset_spanIn_of_le hRξ hxc)
    rintro _ ⟨i, hi, rfl⟩
    exact (hs i).1 hi
  have hes : ∀ i ∈ s, (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξs := fun i hi => by
    have hic : (C.e i : A.K) ∈ closureIdeal ξs R := by
      rw [hcls]
      exact mem_spanIn_of_mem ⟨i, hi, rfl⟩
    exact ((mem_closureIdeal_iff hRs).1 hic).2
  have hdom : Desingularization.LogRegularModels.Dominates ξs ξ := by
    refine ⟨hle, ?_⟩
    rw [nonUnits_eq_spanIn_monomialBase hS C2 hξE hsnc2 hc2]
    refine (spanIn_subset_nonUnits_iff hB hsl hle).2 ?_
    rintro _ ⟨j, rfl⟩
    have hj : (C2.e j : A.K) ∈ Desingularization.LogRegularModels.spanIn ξ {(C.e (f j).1 : A.K)} := by
      rw [← hf j]
      exact mem_spanIn_of_mem rfl
    exact mem_nonUnits_of_mem_spanIn_singleton hB hsl hle hj (hes _ (f j).2)
  have heq := eq_of_mem_spec_of_dominates hB hξl (hB.mid hξs hRξ hle) hdom
  rw [← heq]
  exact hcls
end
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
