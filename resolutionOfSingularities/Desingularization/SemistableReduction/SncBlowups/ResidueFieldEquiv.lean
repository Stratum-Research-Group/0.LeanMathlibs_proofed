import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mul_mem_nonUnits (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {a b : K} (ha : a ∈ R)
    (hb : b ∈ Desingularization.LogRegularModels.nonUnits R) : a * b ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [← hB.nonU_add hR]
  have hab : a * b = (⟨a, ha⟩ : R) • b := rfl
  rw [hab]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hb)

theorem one_not_mem_nonUnits {R : Subalgebra k K} : (1 : K) ∉ Desingularization.LogRegularModels.nonUnits R :=
  fun h => h.2 ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem prod_monomialBase_zpow_mem_nonUnits {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)

theorem latticeRank_eq_zero_of_one_mem (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsLocalSubalgebra R)
    (h1 : (1 : K) ∈ πR) : C.r = 0 := by
  obtain ⟨a₀, ha₀, hmax, hrad⟩ := C.bdry
  have h1r : (1 : K) ∈ Desingularization.LogRegularModels.radical R πR :=
    ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hrad] at h1r
  obtain ⟨n, hn⟩ := h1r.2
  rw [one_pow] at hn
  have hu : ∀ a ∈ C.Q, a = 0 := by
    have ha0 : a₀ = 0 := by
      by_contra hne
      have hm := prod_monomialBase_zpow_mem_nonUnits C ha₀ hne
      obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hn
      apply one_not_mem_nonUnits (R := R)
      rw [← hg]
      exact mul_mem_nonUnits hB hR g.2 hm
    intro a ha
    by_contra hne
    obtain ⟨m, hm⟩ := hmax a ha
    rw [ha0, smul_zero, zero_sub] at hm
    have h1' := prod_monomialBase_zpow_mem_nonUnits C ha hne
    have h2 := prod_monomialBase_zpow_mem_nonUnits C hm (neg_ne_zero.mpr hne)
    apply one_not_mem_nonUnits (R := R)
    have hprod : ((∏ i, C.e i ^ a i : Kˣ) : K) * ((∏ i, C.e i ^ (-a) i : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← Finset.prod_mul_distrib]
      simp [zpow_neg]
    rw [← hprod]
    exact mul_mem_nonUnits hB hR h1'.1 h2
  by_contra hr
  have hv : (fun _ => 1 : Fin C.r → ℤ) ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) :=
    C.gen ▸ AddSubgroup.mem_top _
  have hle : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
    (AddSubgroup.closure_le _).mpr (fun a ha => by simp [hu a ha])
  have h3 := hle hv
  rw [AddSubgroup.mem_bot] at h3
  have hc := congrFun h3 ⟨0, Nat.pos_of_ne_zero hr⟩
  simp at hc

theorem ker_eq_maximalIdeal_of_isResidueMap (hB : SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} [IsLocalRing ξ] {ρ : ξ →ₐ[k] K'} (h : IsResidueMap ξ ρ) :
    RingHom.ker ρ = IsLocalRing.maximalIdeal ξ := by
  ext x
  rw [RingHom.mem_ker, h.2, hB.isU_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

noncomputable def residueFieldEquiv (hB : SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} [IsLocalRing ξ] {ρ : ξ →ₐ[k] K'}
    (h : IsResidueMap ξ ρ) : IsLocalRing.ResidueField ξ ≃ₐ[k] K' :=
  (Ideal.quotientEquivAlgOfEq k (ker_eq_maximalIdeal_of_isResidueMap hB h).symm).trans (Ideal.quotientKerAlgEquivOfSurjective h.1)

theorem exists_isResidueMap (hB : SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} [IsLocalRing ξ] :
    ∃ (K₂ : Type u) (_ : Field K₂) (_ : Algebra k K₂) (ρ : ξ →ₐ[k] K₂), IsResidueMap ξ ρ := by
  refine ⟨IsLocalRing.ResidueField ξ, inferInstance, inferInstance,
    IsScalarTower.toAlgHom k ξ (IsLocalRing.ResidueField ξ), ?_, fun f => ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective x
    exact ⟨y, by rw [IsScalarTower.toAlgHom_apply, IsLocalRing.ResidueField.algebraMap_eq, hy]⟩
  · rw [IsScalarTower.toAlgHom_apply, IsLocalRing.ResidueField.algebraMap_eq,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hB.isU_iff]

end Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut
