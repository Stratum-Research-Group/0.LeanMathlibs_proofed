import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.CoherentMinorsIdealStability
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isResidueMap (hB : SubalgebraSpecProperties k) (ξ : Subalgebra k K) (hξ : IsLocalSubalgebra ξ) :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra k K') (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ := by
  have : IsLocalRing ξ := hB.loc_iff.1 hξ
  refine ⟨IsLocalRing.ResidueField ξ, inferInstance, inferInstance,
    IsScalarTower.toAlgHom k ξ (IsLocalRing.ResidueField ξ), ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    exact ⟨a, by simp⟩
  · intro f
    rw [hB.isU_iff]
    simp [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem isOpenIn_self (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, h1, h2, h3⟩ := hV.pt hX hR
    exact ⟨A, h1, h2, h3⟩⟩

theorem subset_of_isCoherentIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R :=
  (hI.at_pt (isOpenIn_self hV hX) hJ hR).1

theorem spanIn_eq_self_of_isCoherentIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : spanIn R (J R) = J R :=
  (hI.at_pt (isOpenIn_self hV hX) hJ hR).2.1

theorem coe_eq_spanIn_one (R : Subalgebra k K) : (R : Set K) = spanIn R {(1 : K)} := by
  ext x
  unfold spanIn
  rw [SetLike.mem_coe, SetLike.mem_coe, ← Submodule.one_eq_span, Submodule.mem_one]
  constructor
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩; exact y.2

theorem isPrincipalAt_unitIdeal (R : Subalgebra k K) : IsPrincipalAt (unitIdeal : IdealSheaf k K) R :=
  ⟨1, coe_eq_spanIn_one R⟩

theorem one_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one, ← coe_eq_spanIn_one]; exact hπ hf⟩⟩

theorem isMonomialIdeal_of_one_mem {π J : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) (hJ : J R ⊆ R)
    (hJs : spanIn R (J R) = J R) (h1 : (1 : K) ∈ J R) : IsMonomialIdeal π J R := by
  apply Set.Subset.antisymm
  · intro f hf
    have hf' : f ∈ spanIn R {(1 : K)} := by rw [← coe_eq_spanIn_one]; exact hJ hf
    exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_inter h1 (one_mem_monomials hπ))) hf'
  · intro f hf
    rw [← hJs]
    exact Submodule.span_mono Set.inter_subset_left hf

theorem one_mem_of_one_mem_radicalIn {R : Subalgebra k K} {S : Set K} (hS : spanIn R S = S) (h : (1 : K) ∈ radicalIn R S) :
    (1 : K) ∈ S := by
  obtain ⟨_, n, hn⟩ := h
  rw [one_pow, hS] at hn
  exact hn

theorem mem_radicalIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hR : x ∈ R) (h : x ∈ S) : x ∈ radicalIn R S :=
  ⟨hR, 1, by rw [pow_one]; exact Submodule.subset_span h⟩

theorem radicalIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : radicalIn R S ⊆ radicalIn R T :=
  fun _ ⟨hx, n, hn⟩ => ⟨hx, n, Submodule.span_mono h hn⟩

theorem isCutOutByBoundary_of_transverseCutWithBoundaryIdeals {π : IdealSheaf k K} {ξ R : Subalgebra k K} {r : ℕ} {E : Fin r → IdealSheaf k K} {c : ℕ}
    (h : TransverseCutWithBoundaryIdeals π ξ R E c) : IsCutOutByBoundary π ξ R r c := by
  obtain ⟨C, b, hr, hs, hcl, -⟩ := h
  exact ⟨C, b, hs, hr.symm, hcl⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
