import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
import Desingularization.SemistableReduction.SncBlowups.CutStratumFrameDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isResidueMap (hB : SubalgebraSpectrumProperties k) (ξ : Subalgebra k K) (hξ : IsLocalSubalgebra ξ) :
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

theorem isOpenSubspace_self (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, h1, h2, h3⟩ := hV.pt hX hR
    exact ⟨A, h1, h2, h3⟩⟩

theorem subset_of_isCoherentIdeal (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R :=
  (hI.at_pt (isOpenSubspace_self hV hX) hJ hR).1

theorem spanIn_eq_self_of_isCoherentIdeal (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : Desingularization.LogRegularModels.spanIn R (J R) = J R :=
  (hI.at_pt (isOpenSubspace_self hV hX) hJ hR).2.1

theorem coe_eq_spanIn_one (R : Subalgebra k K) : (R : Set K) = Desingularization.LogRegularModels.spanIn R {(1 : K)} := by
  ext x
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, SetLike.mem_coe, ← Submodule.one_eq_span, Submodule.mem_one]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.2

theorem isPrincipalAt_oneIdeal (R : Subalgebra k K) : IsPrincipalAt (oneIdeal : Desingularization.LogRegularModels.IdealSheaf k K) R :=
  ⟨1, coe_eq_spanIn_one R⟩

theorem one_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ Desingularization.LogRegularModels.monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one, ← coe_eq_spanIn_one]; exact hπ hf⟩⟩

theorem isMonomialIdeal_of_one_mem {π J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) (hJ : J R ⊆ R)
    (hJs : Desingularization.LogRegularModels.spanIn R (J R) = J R) (h1 : (1 : K) ∈ J R) : Desingularization.LogRegularModels.IsMonomialIdeal π J R := by
  apply Set.Subset.antisymm
  · intro f hf
    have hf' : f ∈ Desingularization.LogRegularModels.spanIn R {(1 : K)} := by
      rw [← coe_eq_spanIn_one]
      exact hJ hf
    exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_inter h1 (one_mem_monomials hπ))) hf'
  · intro f hf
    rw [← hJs]
    exact Submodule.span_mono Set.inter_subset_left hf

theorem one_mem_of_one_mem_radical {R : Subalgebra k K} {S : Set K} (hS : Desingularization.LogRegularModels.spanIn R S = S) (h : (1 : K) ∈ Desingularization.LogRegularModels.radical R S) :
    (1 : K) ∈ S := by
  obtain ⟨_, n, hn⟩ := h
  rw [one_pow, hS] at hn
  exact hn

theorem mem_radical_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hR : x ∈ R) (h : x ∈ S) : x ∈ Desingularization.LogRegularModels.radical R S :=
  ⟨hR, 1, by rw [pow_one]; exact Submodule.subset_span h⟩

theorem radical_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.radical R S ⊆ Desingularization.LogRegularModels.radical R T :=
  fun _ ⟨hx, n, hn⟩ => ⟨hx, n, Submodule.span_mono h hn⟩

theorem isCutOutByBoundary_of_cutWithBoundaryIdeals {π : Desingularization.LogRegularModels.IdealSheaf k K} {ξ R : Subalgebra k K} {r : ℕ} {E : Fin r → Desingularization.LogRegularModels.IdealSheaf k K} {c : ℕ}
    (h : CutWithBoundaryIdeals π ξ R E c) : IsCutOutByBoundary π ξ R r c := by
  obtain ⟨C, b, hr, hs, hcl, -⟩ := h
  exact ⟨C, b, hs, hr.symm, hcl⟩

theorem isMinimalGeneratingSystem_of_comp_equiv {ξ : Subalgebra k K} {n c : ℕ} (y : Fin c → K) (e : Fin n ≃ Fin c)
    (h : IsMinimalGeneratingSystem ξ (y ∘ e)) : IsMinimalGeneratingSystem ξ y := by
  refine ⟨?_, fun g hg hs l => ?_⟩
  · rw [h.1, EquivLike.range_comp]
  · have := h.2 (g ∘ e) (fun l => hg _) (by
      rw [show (∑ l, (g ∘ e) l * (y ∘ e) l) = ∑ l, g l * y l from
        Equiv.sum_comp e (fun l => g l * y l)]
      exact hs) (e.symm l)
    simpa using this

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
