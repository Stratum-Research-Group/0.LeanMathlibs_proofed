import Desingularization.SemistableReduction.SncBlowups.StratumGenericPoints
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space (hV : NormalVarietyProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {R : Subalgebra k A.K} (hR : R ∈ A.space) : IsEssentiallyFiniteType R := by
  obtain ⟨O, hO, hRO, -⟩ := hV.pt A.F.var hR
  exact ⟨O, hO.1, hO.2.1, hRO⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.mem_space_of_mem_spec (hV : NormalVarietyProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {R ξ : Subalgebra k A.K} (hR : R ∈ A.space) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) : ξ ∈ A.space :=
  ((hV.gen A.F.var hR).1 hξ).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.apply_subset_of_isCoherentIdeal (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) : J R ⊆ R := (hI.at_pt (isOpenSubspace_self hV A.F.var) hJ hR).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.apply_eq_spanIn_of_mem_spec (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    {R ξ : Subalgebra k A.K} (hR : R ∈ A.space) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) : J ξ = Desingularization.LogRegularModels.spanIn ξ (J R) :=
  hI.gen A.F.var hJ hR (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.mem_space_of_mem_spec hV A hR hξ) (hB.spec_iff.1 hξ).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.one_mem_of_mem_spec (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    {R ξ : Subalgebra k A.K} (hR : R ∈ A.space) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (h1 : (1 : A.K) ∈ J R) : (1 : A.K) ∈ J ξ := by
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.apply_eq_spanIn_of_mem_spec hB hV hI A hJ hR hξ]; exact mem_spanIn_of_mem h1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.prod_monomialBase_mem_nonUnits_iff (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {R ξ ζ : Subalgebra k A.K}
    (hR : R ∈ A.space) (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (hsnc : IsSncLogCoord C) (hζ : IsLocalSubalgebra ζ) (hξζ : ξ ≤ ζ) :
    (∏ i, (C.e i : A.K)) ∈ Desingularization.LogRegularModels.nonUnits ζ ↔ A.F.π ξ ⊆ Desingularization.LogRegularModels.nonUnits ζ := by
  have hRE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hR
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  rw [mem_nonUnits_iff_subset_of_radical_eq hB (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.apply_subset_of_isCoherentIdeal hV hI A A.F.idl hR) (hS.mem C hRE hsnc).2.2.2.2
    (Subalgebra.prod_mem _ fun i _ => monomialBase_mem hS C hRE hsnc i) hζ (hRξ.trans hξζ),
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.apply_eq_spanIn_of_mem_spec hB hV hI A A.F.idl hR hξ, spanIn_subset_nonUnits_iff hB hζ hξζ]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isGenericPointOfStratum_of_face (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (hsnc : IsSncLogCoord C) (s : Finset (Fin C.r)) {ξ : Subalgebra k A.K}
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (hcl : closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : A.K)) '' (s : Set (Fin C.r))))
    (hu : ∀ i, i ∉ s → Desingularization.LogRegularModels.IsUnitIn ξ (C.e i))
    (htr : ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k A.K = (s.card : ℕ) + Algebra.trdeg k K') :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ s.card := by
  have hξX := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.mem_space_of_mem_spec hV A hR hξ
  have hξ1 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.one_mem_of_mem_spec hB hV hI A hφ hR hξ h1
  obtain ⟨C2, hsnc2⟩ := hsncφ ξ hξX hξ1
  have hξs : ξ ∈ Desingularization.LogRegularModels.spec ξ := hB.self (hB.spec_iff.1 hξ).1
  have hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C.e i : A.K)) ∈ Desingularization.LogRegularModels.nonUnits ζ ↔ (∏ j, (C2.e j : A.K)) ∈ Desingularization.LogRegularModels.nonUnits ζ) := by
    intro ζ hζ hξζ
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hR hξ C hsnc hζ hξζ, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.prod_monomialBase_mem_nonUnits_iff hB hV hI hS A hξX hξs C2 hsnc2 hζ hξζ]
  obtain ⟨hr, hc⟩ := latticeRank_eq_card_and_numFreeParams_eq_zero_of_face hB hS C (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hR) hsnc s hξ hcl hu htr C2 hsnc2 hbnd
  exact ⟨hξX, hξ1, C2, hsnc2, hc, hr⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_isGenericPointOfStratum_latticeRank (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (hsnc : IsSncLogCoord C) : ∃ ξ, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ C.r ∧ R ≤ ξ := by
  obtain ⟨ξ, hξ, hcl, hu, htr⟩ := exists_face_mem_spec hS C (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hR) hsnc Finset.univ
  have := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isGenericPointOfStratum_of_face hB hV hI hS A hφ hsncφ hR h1 C hsnc Finset.univ hξ hcl hu htr
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact ⟨ξ, this, (hB.spec_iff.1 hξ).2.1⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.rank_eq_of_isGenericPointOfStratum (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hS : SncLogCoordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} {ξ : Subalgebra k A.K}
    {r r' : ℕ} (h : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r) (h' : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r') : r = r' := by
  obtain ⟨hξX, -, C, hsnc, hc, hr⟩ := h
  obtain ⟨-, -, C', hsnc', hc', hr'⟩ := h'
  have hξE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hξX
  obtain ⟨K2, _, _, ρ, hρ⟩ := exists_isResidueMap hB (isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE)
  have t1 := trdeg_eq_add_trdeg_of_isResidueMap hS C hξE hsnc hB K2 ρ hρ
  have t2 := trdeg_eq_add_trdeg_of_isResidueMap hS C' hξE hsnc' hB K2 ρ hρ
  rw [C.dim] at t2
  rw [C.dim] at t1
  have := eq_of_natCast_add_eq_natCast_add t1 t2
  omega
end
end Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
