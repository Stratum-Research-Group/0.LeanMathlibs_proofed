import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.StrictlyStableClosureIdeal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfRegularParameters
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SncBoundaryStrata
open scoped BigOperators
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses MonomialIdealStrictlyStable IsStableUnderIdealOps
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals hiding InvariantOpenClosureStable ExistsStableSncModel SncOfFiniteCoverBlowup IsRestrictionToClosure ExistsStableIdealSncNearClosure MonomialIdealProperties IsStablePrincipal StableIdealsRestrictAndPullBack ExistsRestrictionToClosure StratumHypotheses IsStrictlyStable RestrictionGoodNearLocus StrictlyStableProperties SncWhereRadiusUnit IsSncOffLocus IsPrincipalSncOffLocus IsGenericPointOfStratum IsIsoOffLocus
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) (T : Set K) : Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn ξ T := by
  apply Set.Subset.antisymm
  · exact (Submodule.span_le.2 (spanIn_subset_spanIn_of_le h) : Submodule.span ξ (Desingularization.LogRegularModels.spanIn R T) ≤ Submodule.span ξ T)
  · exact (Submodule.span_mono (fun x hx => mem_spanIn_of_mem hx) : Submodule.span ξ T ≤ Submodule.span ξ (Desingularization.LogRegularModels.spanIn R T))

section
variable {k : Type u} [Field k]

open Classical in
theorem exists_cutWithBoundaryIdeals_of_isStratumGenericPoint (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : UniformizerFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {N : ℕ}
    {E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K} (hP : SncBoundaryOffZeroLocus A φ E) {ξ : Subalgebra k A.K} {r : ℕ} (hξ : IsStratumGenericPoint A φ ξ r) :
    ∃ α : Fin r → Fin N, ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R →
      (∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ¬ R ≤ ξ') → CutWithBoundaryIdeals A.F.π ξ R (fun i => E (α i)) 0 := by
  obtain ⟨C2, β, hsnc2, hc2, hCr, hE, hE1⟩ := exists_isSncLogCoord_of_isStratumGenericPoint hB hV hI hS A hP hξ
  refine ⟨fun i => β (Fin.cast hCr.symm i), fun R hR hRξ h1 hdeep => ?_⟩
  have hξX := hξ.1
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hξl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE
  have hξR : ξ ∈ Desingularization.LogRegularModels.spec R := (hV.gen A.F.var hR).2 ⟨hξX, hRξ⟩
  have hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ := hP.phi.1.1
  have hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R := fun R hR h1 => by
    obtain ⟨C, -, hs, -⟩ := hP.loc R hR h1; exact ⟨C, hs⟩
  obtain ⟨C, γ, hsnc, hEγ, -⟩ := hP.loc R hR h1
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  obtain ⟨f, hf, hcl⟩ := closureIdeal_eq_spanIn_monomialBase_of_le hB hV hI hS A hR C hsnc hξX C2 hsnc2 hc2 hRξ
    (Finset.univ.filter (fun i => (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ)) (fun i => by simp)
  have hscard : (Finset.univ.filter (fun i => (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ)).card = r := by
    have := Fintype.card_congr f; rw [Fintype.card_fin, Fintype.card_coe] at this; omega
  have hsall : ∀ i, (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ := by
    intro i
    by_contra hi
    have his : i ∉ Finset.univ.filter (fun i => (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ) := fun h => hi (Finset.mem_filter.1 h).2
    obtain ⟨ξp, hξp, hclp, hup, htrp⟩ := exists_face_mem_spec hS C hRE hsnc (insert i (Finset.univ.filter (fun i => (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ)))
    have hst := isStratumGenericPoint_face hB hV hI hS A hφ hsncφ hR h1 C hsnc _ hξp hclp hup htrp
    rw [Finset.card_insert_of_notMem his, hscard] at hst
    exact hdeep ξp (r + 1) (Nat.lt_succ_self r) hst (hB.spec_iff.1 hξp).2.1
  have hsu : Finset.univ.filter (fun i => (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ) = Finset.univ := Finset.filter_true_of_mem fun i _ => hsall i
  let σ : Fin C2.r ≃ Fin C.r := f.trans (Equiv.subtypeUnivEquiv fun i => Finset.mem_filter.2 ⟨Finset.mem_univ i, hsall i⟩)
  have hσ : ∀ j, σ j = (f j).1 := fun j => rfl
  have hrr : C2.r = C.r := by simpa using Fintype.card_congr σ
  obtain ⟨Z2, hc2', -⟩ := exists_boundaryComponents_mem_spec hS C2 hξE hsnc2 hB (hB.self hξl) id Function.injective_id
    (fun j => (hS.mem C2 hξE hsnc2).1 j)
  have hβγ : ∀ j, β j = γ (σ j) := by
    intro j
    have hEξ : E (γ (σ j)) ξ = Desingularization.LogRegularModels.spanIn ξ {(C.e (σ j) : A.K)} := by
      rw [eq_spanIn_of_mem_spec hB hV hI A (hP.st _).1.1 hR hξR, hEγ, spanIn_spanIn_of_le (hB.spec_iff.1 hξR).2.1]
    have hnot1 : (1 : A.K) ∉ E (γ (σ j)) ξ := by
      rw [hEξ]; intro h
      exact (spanIn_subset_nonUnits hB hξl (by rintro _ rfl; exact hsall _) h).2 (isUnitIn_one ξ)
    obtain ⟨j', hj'⟩ : γ (σ j) ∈ Set.range β := by
      by_contra h; exact hnot1 (hE1 _ h)
    have hsp : Desingularization.LogRegularModels.spanIn ξ {(C2.e j' : A.K)} = Desingularization.LogRegularModels.spanIn ξ {(C2.e j : A.K)} := by
      rw [← hE j', hj', hEξ, hσ, ← hf j]
    by_contra hne
    have hjj : j' ≠ j := fun h => hne (by subst h; exact hj')
    have : (C2.e j : A.K) ∈ Desingularization.LogRegularModels.spanIn ξ {(C2.e j' : A.K)} := by rw [hsp]; exact mem_spanIn_of_mem rfl
    exact (mem_nonUnits_of_mem_spanIn_singleton hB (hc2'.loc j') (hc2'.le j') this (hc2'.non j')).2 (hc2'.unit j' j hjj.symm)
  have hmem := hS.mem C hRE hsnc
  have hrange : Set.range (fun j => (C.e (σ j) : A.K)) = Set.range (fun i => (C.e i : A.K)) :=
    σ.surjective.range_comp (fun i => (C.e i : A.K))
  obtain ⟨C', hsnc', h1', h2', he', -⟩ := exists_isSncLogCoord_of_regularParameters (R := R) (πR := A.F.π R) (fun j => C.e (σ j)) C.y C.W
    (by rw [hmem.2.2.2.1, hrange]) C.res C.sep (by rw [C.dim, hrr])
    (by rw [hmem.2.2.2.2]; congr 2; exact (Equiv.prod_comp σ (fun i => (C.e i : A.K))).symm)
  have hrC : r = C'.r := (h1'.trans hCr).symm
  refine ⟨C', (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin C'.c), hrC, hsnc', ?_, fun i => ?_⟩
  · rw [hcl, hsu, Finset.coe_univ, Set.image_univ]
    have hy : Set.range (fun l : Fin 0 => C'.y ((Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin C'.c) l)) = ∅ :=
      Set.range_eq_empty _
    rw [hy, Set.union_empty]
    congr 1
    ext x; constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast h1'.symm (σ.symm i), by show (C'.e _ : A.K) = _; rw [he']; simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ (Fin.cast h1' i), (he' i).symm⟩
  · show E (β (Fin.cast hCr.symm i)) R = _
    rw [hβγ, hEγ, he']
    congr 3
end
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
