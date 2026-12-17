import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StratumTranscendenceDegree
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem isOpenIn_self (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun R hR => by obtain ⟨A, h1, h2, h3⟩ := hV.pt hX hR; exact ⟨A, h1, h2, h3⟩⟩

theorem isEssentiallyFiniteType_of_mem_space (hV : VarietyProperties k) (A : LocalizedFrame k) {R : Subalgebra k A.K} (hR : R ∈ A.space) : IsEssentiallyFiniteType R := by
  obtain ⟨O, hO, hRO, -⟩ := hV.pt A.F.var hR
  exact ⟨O, hO.1, hO.2.1, hRO⟩

theorem mem_space_of_mem_spec (hV : VarietyProperties k) (A : LocalizedFrame k) {R ξ : Subalgebra k A.K} (hR : R ∈ A.space) (hξ : ξ ∈ spec R) : ξ ∈ A.space :=
  ((hV.gen A.F.var hR).1 hξ).1

theorem subset_of_isCoherentIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) : J R ⊆ R := (hI.at_pt (isOpenIn_self hV A.F.var) hJ hR).1

theorem eq_spanIn_of_mem_spec (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J)
    {R ξ : Subalgebra k A.K} (hR : R ∈ A.space) (hξ : ξ ∈ spec R) : J ξ = spanIn ξ (J R) :=
  hI.gen A.F.var hJ hR (mem_space_of_mem_spec hV A hR hξ) (hB.spec_iff.1 hξ).2.1

theorem one_mem_of_mem_spec (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J)
    {R ξ : Subalgebra k A.K} (hR : R ∈ A.space) (hξ : ξ ∈ spec R) (h1 : (1 : A.K) ∈ J R) : (1 : A.K) ∈ J ξ := by
  rw [eq_spanIn_of_mem_spec hB hV hI A hJ hR hξ]
  exact mem_spanIn_of_mem h1

theorem prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {R ξ ζ : Subalgebra k A.K}
    (hR : R ∈ A.space) (hξ : ξ ∈ spec R) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) (hζ : IsLocalSubalgebra ζ) (hξζ : ξ ≤ ζ) :
    (∏ i, (C.e i : A.K)) ∈ nonUnitsIn ζ ↔ A.F.π ξ ⊆ nonUnitsIn ζ := by
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  rw [mem_nonUnitsIn_iff_subset_of_radicalIn_eq hB (subset_of_isCoherentIdeal hV hI A A.F.idl hR) (hS.mem C hRE hsnc).2.2.2.2
    (Subalgebra.prod_mem _ fun i _ => baseUnits_mem hS C hRE hsnc i) hζ (hRξ.trans hξζ),
    eq_spanIn_of_mem_spec hB hV hI A A.F.idl hR hξ, spanIn_subset_nonUnitsIn_iff hB hζ hξζ]

theorem isStratumGenericPoint_of_closureIdeal_eq_spanIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    (hφ : IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) (s : Finset (Fin C.r)) {ξ : Subalgebra k A.K}
    (hξ : ξ ∈ spec R) (hcl : closureIdeal ξ R = spanIn R ((fun i => (C.e i : A.K)) '' (s : Set (Fin C.r))))
    (hu : ∀ i, i ∉ s → IsUnitIn ξ (C.e i))
    (htr : ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k A.K = (s.card : ℕ) + Algebra.trdeg k K') :
    IsStratumGenericPoint A φ ξ s.card := by
  have hξX := mem_space_of_mem_spec hV A hR hξ
  have hξ1 := one_mem_of_mem_spec hB hV hI A hφ hR hξ h1
  obtain ⟨C2, hsnc2⟩ := hsncφ ξ hξX hξ1
  have hξs : ξ ∈ spec ξ := hB.self (hB.spec_iff.1 hξ).1
  have hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C.e i : A.K)) ∈ nonUnitsIn ζ ↔ (∏ j, (C2.e j : A.K)) ∈ nonUnitsIn ζ) := by
    intro ζ hζ hξζ
    rw [prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hR hξ C hsnc hζ hξζ, prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX hξs C2 hsnc2 hζ hξζ]
  obtain ⟨hr, hc⟩ := numMonomials_eq_card_and_numFreeParams_eq_zero hB hS C (isEssentiallyFiniteType_of_mem_space hV A hR) hsnc s hξ hcl hu htr C2 hsnc2 hbnd
  exact ⟨hξX, hξ1, C2, hsnc2, hc, hr⟩

theorem exists_isStratumGenericPoint_numMonomials (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    (hφ : IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) : ∃ ξ, IsStratumGenericPoint A φ ξ C.r ∧ R ≤ ξ := by
  obtain ⟨ξ, hξ, hcl, hu, htr⟩ := exists_mem_spec_closureIdeal_eq_spanIn hS C (isEssentiallyFiniteType_of_mem_space hV A hR) hsnc Finset.univ
  have := isStratumGenericPoint_of_closureIdeal_eq_spanIn hB hV hI hS A hφ hsncφ hR h1 C hsnc Finset.univ hξ hcl hu htr
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact ⟨ξ, this, (hB.spec_iff.1 hξ).2.1⟩

theorem rank_eq_of_isStratumGenericPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K} {ξ : Subalgebra k A.K}
    {r r' : ℕ} (h : IsStratumGenericPoint A φ ξ r) (h' : IsStratumGenericPoint A φ ξ r') : r = r' := by
  obtain ⟨hξX, -, C, hsnc, hc, hr⟩ := h
  obtain ⟨-, -, C', hsnc', hc', hr'⟩ := h'
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  obtain ⟨K2, _, _, ρ, hρ⟩ := exists_isResidueMap hB (isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE)
  have t1 := trdeg_eq_numMonomials_add_numFreeParams_add_trdeg hS C hξE hsnc hB K2 ρ hρ
  have t2 := trdeg_eq_numMonomials_add_numFreeParams_add_trdeg hS C' hξE hsnc' hB K2 ρ hρ
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_alephZero_of_isEssentiallyFiniteType hξE)
  rw [hN] at t1 t2
  have := eq_of_natCast_add_eq_natCast_add t1 t2
  omega
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
