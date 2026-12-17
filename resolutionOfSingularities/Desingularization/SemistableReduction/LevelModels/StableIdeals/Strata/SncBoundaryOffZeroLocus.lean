import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.RankOneClosureIdeal
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SncBoundaryStrata
open scoped BigOperators
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem eq_of_closureIdeal_eq (hB : SubalgebraSpectrumProperties k) {K : Type u} [Field K] [Algebra k K] {R ξ ζ : Subalgebra k K}
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (hζ : ζ ∈ Desingularization.LogRegularModels.spec R) (h : closureIdeal ξ R = closureIdeal ζ R) : ξ = ζ := by
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hRζ : R ≤ ζ := (hB.spec_iff.1 hζ).2.1
  apply le_antisymm
  · refine le_of_forall_mem_nonUnits hB hξ hζ fun x hx hn => ?_
    have hmem : x ∈ closureIdeal ζ R := (mem_closureIdeal_iff hRζ).2 ⟨hx, hn⟩
    rw [← h] at hmem
    exact ((mem_closureIdeal_iff hRξ).1 hmem).2
  · refine le_of_forall_mem_nonUnits hB hζ hξ fun x hx hn => ?_
    have hmem : x ∈ closureIdeal ξ R := (mem_closureIdeal_iff hRξ).2 ⟨hx, hn⟩
    rw [h] at hmem
    exact ((mem_closureIdeal_iff hRζ).1 hmem).2

theorem exists_rankOne_strata_closureIdeal_eq_monomialBase (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : UniformizerFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (hsnc : IsSncLogCoord C) :
    ∃ Z : Fin C.r → Subalgebra k A.K, (∀ i, Z i ∈ Desingularization.LogRegularModels.spec R) ∧ (∀ i, closureIdeal (Z i) R = Desingularization.LogRegularModels.spanIn R {(C.e i : A.K)}) ∧
      (∀ i j, j ≠ i → Desingularization.LogRegularModels.IsUnitIn (Z i) (C.e j)) ∧ ∀ i, IsStratumGenericPoint A φ (Z i) 1 := by
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  choose Z hZ hcl hu htr using fun i => exists_face_mem_spec hS C hRE hsnc {i}
  refine ⟨Z, hZ, fun i => by rw [hcl i]; simp, fun i j hj => hu i j (by simpa using hj), fun i => ?_⟩
  have hst := isStratumGenericPoint_face hB hV hI hS A hφ hsncφ hR h1 C hsnc {i} (hZ i) (hcl i) (hu i) (htr i)
  rwa [Finset.card_singleton] at hst

theorem exists_sncBoundaryOffZeroLocus (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (hK : KrullProperty k) (hSt : StrictStabilityProperties k)
    (A : UniformizerFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (hφ : A.IsStableIdeal φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) :
    ∃ (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K), SncBoundaryOffZeroLocus A φ E := by
  classical
  set T := (setOf_isStratumGenericPoint_one_finite hB hV hI hS hK A φ).toFinset with hT
  have hmemT : ∀ ζ, ζ ∈ T ↔ IsStratumGenericPoint A φ ζ 1 := fun ζ => Set.Finite.mem_toFinset _
  let eqv : {x // x ∈ T} ≃ Fin T.card := T.equivFin
  refine ⟨T.card, fun l => closureIdeal (eqv.symm l).1, ⟨hφ, fun l => isStableIdeal_closureIdeal_of_rankOne hB hV hI hS hSt A
    ((hmemT _).1 (eqv.symm l).2), fun R hR h1 => ?_⟩⟩
  obtain ⟨C, hsnc⟩ := hsncφ R hR h1
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ := hφ.1.1
  obtain ⟨Z, hZ, hcl, hu, hZ1⟩ := exists_rankOne_strata_closureIdeal_eq_monomialBase hB hV hI hS A hφI hsncφ hR h1 C hsnc
  have hZT : ∀ i, Z i ∈ T := fun i => (hmemT _).2 (hZ1 i)
  have heZ : ∀ i, (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits (Z i) := fun i => by
    have hmem : (C.e i : A.K) ∈ closureIdeal (Z i) R := by rw [hcl i]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff (hB.spec_iff.1 (hZ i)).2.1).1 hmem).2
  let α : Fin C.r → Fin T.card := fun i => eqv ⟨Z i, hZT i⟩
  have hinj : Function.Injective α := by
    intro i j hij
    have hZij : Z i = Z j := congrArg Subtype.val (eqv.injective hij)
    by_contra hne
    have hi := heZ i
    rw [hZij] at hi
    exact hi.2 (hu j i hne)
  refine ⟨C, ⟨α, hinj⟩, hsnc, fun i => ?_, fun l hl => ?_⟩
  · show closureIdeal (eqv.symm (eqv ⟨Z i, hZT i⟩)).1 R = _
    rw [Equiv.symm_apply_apply]
    exact hcl i
  · set ζ := (eqv.symm l).1 with hζdef
    by_cases hRζ : R ≤ ζ
    · exfalso
      have hζ1 : IsStratumGenericPoint A φ ζ 1 := (hmemT _).1 (eqv.symm l).2
      obtain ⟨i, hi⟩ := exists_closureIdeal_eq_spanIn_monomialBase_of_rankOne hB hV hI hS A hR C hsnc hζ1 hRζ
      have hζR : ζ ∈ Desingularization.LogRegularModels.spec R := (hV.gen A.F.var hR).2 ⟨hζ1.1, hRζ⟩
      have hζZ : ζ = Z i := eq_of_closureIdeal_eq hB hζR (hZ i) (by rw [hi, hcl i])
      apply hl
      refine ⟨i, ?_⟩
      show eqv ⟨Z i, hZT i⟩ = l
      rw [← Equiv.apply_symm_apply eqv l]
      congr 1
      exact Subtype.ext hζZ.symm
    · exact ⟨R.one_mem, fun h => absurd h hRζ⟩
end
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
