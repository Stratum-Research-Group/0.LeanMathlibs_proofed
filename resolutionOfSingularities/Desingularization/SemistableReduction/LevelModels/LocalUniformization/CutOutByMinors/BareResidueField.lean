import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mul_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {a b : K} (ha : a ∈ R)
    (hb : b ∈ nonunitsIn R) : a * b ∈ nonunitsIn R := by
  rw [← hB.nonU_add hR]
  have : a * b = (⟨a, ha⟩ : R) • b := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hb)

theorem one_not_mem_nonunitsIn {R : Subalgebra vk.integer K} : (1 : K) ∉ nonunitsIn R :=
  fun h => h.2 ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem monomialTerm_mem_nonunitsIn {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) {q : k × (Fin C.r → ℤ)} (ha : q ∈ C.monoid)
    (h0 : q.1 ≠ 0) (hn : (q.1⁻¹, -q.2) ∉ C.monoid) : monomialTerm C.e q ∈ nonunitsIn R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨q, ha, h0, hn, rfl⟩)

theorem monomialRank_eq_zero_of_one_mem (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) (hR : IsLocalSubalgebra R)
    (h1 : (1 : K) ∈ πR) : C.r = 0 := by
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  have h1r : (1 : K) ∈ radical R πR :=
    ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hrad] at h1r
  obtain ⟨n, hn⟩ := h1r.2
  rw [one_pow] at hn
  by_cases hm : C.m = 0
  · exact (C.hor hm).1
  exfalso
  have hq : ((ϖ, 0) : k × (Fin C.r → ℤ)) ∈ C.monoid := by
    simp only [LogCoordinates.monoid, polytopeMonoid, Set.mem_ofPred_eq]
    intro s; simpa using hϖ1.le
  have hq' : ((ϖ, 0) : k × (Fin C.r → ℤ)).1⁻¹ ∉ ({0} : Set k) ∧
      (((ϖ, 0) : k × (Fin C.r → ℤ)).1⁻¹, -((ϖ, 0) : k × (Fin C.r → ℤ)).2) ∉ C.monoid := by
    refine ⟨by simpa using hϖ0, fun h => ?_⟩
    simp only [LogCoordinates.monoid, polytopeMonoid, Set.mem_ofPred_eq] at h
    have h' := h ⟨0, Nat.pos_of_ne_zero hm⟩
    simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at h'
    have hpos : 0 < vk ϖ := (Valuation.pos_iff vk).2 hϖ0
    exact absurd ((inv_le_one₀ hpos).1 h') (not_le.2 hϖ1)
  have hm' := monomialTerm_mem_nonunitsIn C hq hϖ0 hq'.2
  have ht : monomialTerm C.e ((ϖ, 0) : k × (Fin C.r → ℤ)) = algebraMap k K ϖ := by simp [monomialTerm]
  rw [ht] at hm'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hn
  apply one_not_mem_nonunitsIn (R := R)
  rw [← hg]; exact mul_mem_nonunitsIn hB hR g.2 hm'

theorem ker_eq_maximalIdeal_of_isResidueMap (hB : SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} [IsLocalRing ξ] {ρ : ξ →ₐ[vk.integer] K'} (h : IsResidueMap ξ ρ) :
    RingHom.ker ρ = IsLocalRing.maximalIdeal ξ := by
  ext x
  rw [RingHom.mem_ker, h.2, hB.isU_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

noncomputable def residueFieldEquiv (hB : SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} [IsLocalRing ξ] {ρ : ξ →ₐ[vk.integer] K'}
    (h : IsResidueMap ξ ρ) : IsLocalRing.ResidueField ξ ≃ₐ[vk.integer] K' :=
  (Ideal.quotientEquivAlgOfEq vk.integer (ker_eq_maximalIdeal_of_isResidueMap hB h).symm).trans (Ideal.quotientKerAlgEquivOfSurjective h.1)

def BareResidueField (ξ : Subalgebra vk.integer K) [IsLocalRing ξ] : Type u := IsLocalRing.ResidueField ξ

instance instFieldResF (ξ : Subalgebra vk.integer K) [IsLocalRing ξ] : Field (BareResidueField ξ) :=
  inferInstanceAs (Field (IsLocalRing.ResidueField ξ))

theorem exists_isResidueMap (hB : SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} [IsLocalRing ξ] (hh : ∀ a : k, algebraMap k K a ∈ ξ) :
    ∃ (K₂ : Type u) (_ : Field K₂) (_ : Algebra k K₂) (ρ : ξ →ₐ[vk.integer] K₂), IsResidueMap ξ ρ := by
  let κ : k →+* BareResidueField ξ := (IsLocalRing.residue ξ).comp ((algebraMap k K).codRestrict ξ hh)
  letI : Algebra k (BareResidueField ξ) := κ.toAlgebra
  let ρ₀ : ξ →+* BareResidueField ξ := IsLocalRing.residue ξ
  refine ⟨BareResidueField ξ, inferInstance, inferInstance, { toRingHom := ρ₀, commutes' := fun r => congrArg (IsLocalRing.residue ξ) (Subtype.ext rfl) }, ?_, fun f => ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective x
    exact ⟨y, hy⟩
  · show IsLocalRing.residue ξ f = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hB.isU_iff]

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary
