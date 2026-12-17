import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.ClosureIdealMonomial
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

theorem spanIn_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : Desingularization.LogRegularModels.spanIn R T ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact R.zero_mem
  | add x x' _ _ h1 h2 => exact R.add_mem h1 h2
  | smul a x _ h1 => exact R.mul_mem a.2 h1

theorem closureIdeal_self (ξ : Subalgebra k K) : closureIdeal ξ ξ = Desingularization.LogRegularModels.nonUnits ξ := by
  ext f; rw [mem_closureIdeal_iff le_rfl]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

section
variable {k : Type u} [Field k]

theorem exists_isSncLogCoord_of_isStratumGenericPoint (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : UniformizerFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {N : ℕ}
    {E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K} (hP : SncBoundaryOffZeroLocus A φ E) {ξ : Subalgebra k A.K} {r : ℕ} (hξ : IsStratumGenericPoint A φ ξ r) :
    ∃ (C : Desingularization.LogRegularModels.LogCoordinates ξ (A.F.π ξ)) (β : Fin C.r ↪ Fin N), IsSncLogCoord C ∧ C.c = 0 ∧ C.r = r ∧
      (∀ i, E (β i) ξ = Desingularization.LogRegularModels.spanIn ξ {(C.e i : A.K)}) ∧ ∀ l, l ∉ Set.range β → (1 : A.K) ∈ E l ξ := by
  obtain ⟨hξX, h1, C', hsnc', hc', hr'⟩ := hξ
  obtain ⟨C, β, hsnc, hE, hE1⟩ := hP.loc ξ hξX h1
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hξl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE
  have hξs : ξ ∈ Desingularization.LogRegularModels.spec ξ := hB.self hξl
  have hcl : closureIdeal ξ ξ = Desingularization.LogRegularModels.spanIn ξ ((fun i => (C'.e i : A.K)) '' ((Finset.univ : Finset (Fin C'.r)) : Set (Fin C'.r))) := by
    rw [closureIdeal_self, nonUnits_eq_spanIn_monomialBase hS C' hξE hsnc' hc', Finset.coe_univ, Set.image_univ]
  have htr : ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k A.K = ((Finset.univ : Finset (Fin C'.r)).card : ℕ) + Algebra.trdeg k K' := by
    intro K' _ _ ρ hρ
    have := trdeg_eq_add_trdeg_of_isResidueMap hS C' hξE hsnc' hB K' ρ hρ
    rw [hc', Nat.add_zero] at this
    simpa using this
  have hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C'.e i : A.K)) ∈ Desingularization.LogRegularModels.nonUnits ζ ↔ (∏ j, (C.e j : A.K)) ∈ Desingularization.LogRegularModels.nonUnits ζ) := by
    intro ζ hζ hξζ
    rw [prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hξX hξs C' hsnc' hζ hξζ, prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hξX hξs C hsnc hζ hξζ]
  obtain ⟨hr, hc⟩ := latticeRank_eq_card_and_numFreeParams_eq_zero_of_face hB hS C' hξE hsnc' Finset.univ hξs hcl (fun i hi => absurd (Finset.mem_univ i) hi)
    htr C hsnc hbnd
  refine ⟨C, β, hsnc, hc, by rw [hr, Finset.card_univ, Fintype.card_fin, hr'], hE, hE1⟩

theorem monomialBase_mem_monomials (hS : SncLogCoordProperties k) {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (hR : IsEssentiallyFiniteType R) (hsnc : IsSncLogCoord C) (hπR : π R ⊆ R) (i : Fin C.r) :
    (C.e i : K) ∈ Desingularization.LogRegularModels.monomials π R := by
  classical
  refine ⟨monomialBase_mem hS C hR hsnc i, Units.ne_zero _, fun t ht => ?_⟩
  have : t ∈ Desingularization.LogRegularModels.radical R (π R) := ⟨hπR ht, 1, by rw [pow_one]; exact mem_spanIn_of_mem ht⟩
  rw [(hS.mem C hR hsnc).2.2.2.2] at this
  obtain ⟨htR, n, hn⟩ := this
  refine ⟨htR, n, spanIn_singleton_subset_of_mem ?_ hn⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (C.e j : K)) (Finset.mem_univ i), mul_comm]
  exact mem_spanIn_singleton_iff.2 ⟨_, Subalgebra.prod_mem _ fun j _ => monomialBase_mem hS C hR hsnc j, rfl⟩

theorem isMonomialIdeal_closureIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : UniformizerFrame k) {ξ : Subalgebra k A.K}
    (hξX : ξ ∈ A.space) (C2 : Desingularization.LogRegularModels.LogCoordinates ξ (A.F.π ξ)) (hsnc2 : IsSncLogCoord C2) (hc2 : C2.c = 0) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (hsR : Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) : Desingularization.LogRegularModels.IsMonomialIdeal A.F.π (closureIdeal ξ) R := by
  classical
  obtain ⟨C, hsnc⟩ := hsR
  have hπR := subset_of_mem_space hV hI A A.F.idl hR
  unfold Desingularization.LogRegularModels.IsMonomialIdeal
  by_cases hRξ : R ≤ ξ
  · obtain ⟨-, -, hcl⟩ := closureIdeal_eq_spanIn_monomialBase_of_le hB hV hI hS A hR C hsnc hξX C2 hsnc2 hc2 hRξ
      (Finset.univ.filter (fun i => (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ)) (fun i => by simp)
    rw [hcl]
    apply Set.Subset.antisymm
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨mem_spanIn_of_mem ⟨i, hi, rfl⟩, monomialBase_mem_monomials hS C (isEssentiallyFiniteType_of_mem_space hV A hR) hsnc hπR i⟩
    · intro x hx
      have : Submodule.span R (Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : A.K)) ''
          ((Finset.univ.filter (fun i => (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ) : Finset (Fin C.r)) : Set (Fin C.r))) ∩
          Desingularization.LogRegularModels.monomials A.F.π R) ≤ _ := Submodule.span_le.2 (fun y hy => hy.1)
      exact this hx
  · have hcl : closureIdeal ξ R = (R : Set A.K) := by
      ext x; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hRξ⟩⟩
    rw [hcl]
    apply Set.Subset.antisymm
    · intro x hx
      have h1 : (1 : A.K) ∈ (R : Set A.K) ∩ Desingularization.LogRegularModels.monomials A.F.π R :=
        ⟨R.one_mem, R.one_mem, one_ne_zero, fun t ht => ⟨hπR ht, 1, by
          rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨t, hπR ht, (mul_one t).symm⟩⟩⟩
      have := mul_mem_spanIn hx (mem_spanIn_of_mem (R := R) h1)
      rwa [mul_one] at this
    · exact spanIn_subset fun y hy => hy.1
end
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
