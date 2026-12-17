import Desingularization.SemistableReduction.SncBlowups.SncOffLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.RankOneStratumIdeals
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_isGenericPointOfStratum_one_faces (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (hsnc : IsSncLogCoord C) :
    ∃ Z : Fin C.r → Subalgebra k A.K, (∀ i, Z i ∈ Desingularization.LogRegularModels.spec R) ∧ (∀ i, closureIdeal (Z i) R = Desingularization.LogRegularModels.spanIn R {(C.e i : A.K)}) ∧
      (∀ i j, j ≠ i → Desingularization.LogRegularModels.IsUnitIn (Z i) (C.e j)) ∧ ∀ i, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ (Z i) 1 := by
  have hRE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hR
  choose Z hZ hcl hu htr using fun i => exists_face_mem_spec hS C hRE hsnc {i}
  refine ⟨Z, hZ, fun i => by rw [hcl i]; simp, fun i j hj => hu i j (by simpa using hj), fun i => ?_⟩
  have := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isGenericPointOfStratum_of_face hB hV hI hS A hφ hsncφ hR h1 C hsnc {i} (hZ i) (hcl i) (hu i) (htr i)
  rwa [Finset.card_singleton] at this

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_isSncOffLocus (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (hK : KrullProperty k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (hφ : A.IsStable φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) :
    ∃ (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K), _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsSncOffLocus A φ E := by
  classical
  set T := (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.finite_setOf_isGenericPointOfStratum_one hB hV hI hS hK A φ).toFinset with hT
  have hmemT : ∀ ζ, ζ ∈ T ↔ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ζ 1 := fun ζ => Set.Finite.mem_toFinset _
  let eqv : {x // x ∈ T} ≃ Fin T.card := T.equivFin
  refine ⟨T.card, fun l => closureIdeal (eqv.symm l).1, ⟨hφ, fun l => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isStable_closureIdeal_of_rank_one hB hV hI hS hSt A
    ((hmemT _).1 (eqv.symm l).2), fun R hR h1 => ?_⟩⟩
  obtain ⟨C, hsnc⟩ := hsncφ R hR h1
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ := hφ.1.1
  obtain ⟨Z, hZ, hcl, hu, hZ1⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_isGenericPointOfStratum_one_faces hB hV hI hS A hφI hsncφ hR h1 C hsnc
  have hZT : ∀ i, Z i ∈ T := fun i => (hmemT _).2 (hZ1 i)
  have hRE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hR
  have heZ : ∀ i, (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits (Z i) := fun i => by
    have : (C.e i : A.K) ∈ closureIdeal (Z i) R := by rw [hcl i]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff (hB.spec_iff.1 (hZ i)).2.1).1 this).2
  let α : Fin C.r → Fin T.card := fun i => eqv ⟨Z i, hZT i⟩
  have hinj : Function.Injective α := by
    intro i j hij
    have hZij : Z i = Z j := congrArg Subtype.val (eqv.injective hij)
    by_contra hne
    have := heZ i
    rw [hZij] at this
    exact this.2 (hu j i hne)
  refine ⟨C, ⟨α, hinj⟩, hsnc, fun i => ?_, fun l hl => ?_⟩
  · show closureIdeal (eqv.symm (eqv ⟨Z i, hZT i⟩)).1 R = _
    rw [Equiv.symm_apply_apply]
    exact hcl i
  · set ζ := (eqv.symm l).1 with hζdef
    by_cases hRζ : R ≤ ζ
    · exfalso
      have hζ1 : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ζ 1 := (hmemT _).1 (eqv.symm l).2
      obtain ⟨i, hi⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_closureIdeal_eq_span_monomialBase_of_rank_one hB hV hI hS A hR C hsnc hζ1 hRζ
      have hζR : ζ ∈ Desingularization.LogRegularModels.spec R := (hV.gen A.F.var hR).2 ⟨hζ1.1, hRζ⟩
      have : ζ = Z i := eq_of_closureIdeal_eq hB hζR (hZ i) (by rw [hi, hcl i])
      apply hl
      refine ⟨i, ?_⟩
      show eqv ⟨Z i, hZT i⟩ = l
      rw [← Equiv.apply_symm_apply eqv l]
      congr 1
      exact Subtype.ext this.symm
    · exact ⟨R.one_mem, fun h => absurd h hRζ⟩
end
end Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
