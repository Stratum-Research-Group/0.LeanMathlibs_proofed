import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.GeneratedFace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
namespace GeneratedFaces
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma nonunitsIn_subset_radical_of_dvr (hB : SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} [IsDiscreteValuationRing ξ] {f : K}
    (hf : f ∈ nonunitsIn ξ) (hf0 : f ≠ 0) : nonunitsIn ξ ⊆ radical ξ {f} := by
  intro x hx
  have hfξ : ({f} : Set K) ⊆ ξ := by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hf.1
  refine (mem_radical_iff_mem_radical_ideal_span hfξ ⟨x, hx.1⟩).mpr ?_
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro P ⟨hIP, hP⟩
  have hfP : (⟨f, hf.1⟩ : ξ) ∈ P := hIP (Ideal.subset_span (Set.mem_singleton_iff.mpr rfl))
  have hPb : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hfP
    exact hf0 (congrArg Subtype.val hfP)
  have hPm : Ideal.IsMaximal P := by
    have := hP
    exact IsPrime.to_maximal_ideal hPb
  rw [IsLocalRing.eq_maximalIdeal hPm, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact hx.2 ((hB.isU_iff _).mpr hu)

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma exists_isUnitIn_div_pow_of_dvr (hB : SpecLocalizationProperties vk) {ξ : Subalgebra vk.integer K} [IsDiscreteValuationRing ξ] {t : K} (ht : t ∈ ξ)
    (hmax : nonunitsIn ξ = span ξ {t}) {x : K} (hx : x ∈ ξ) (hx0 : x ≠ 0) : ∃ n : ℕ, IsUnitIn ξ (x / t ^ n) := by
  have himg : ((↑) '' ({⟨t, ht⟩} : Set ξ) : Set K) = {t} := by simp
  have hM : IsLocalRing.maximalIdeal ξ = Ideal.span {(⟨t, ht⟩ : ξ)} := by
    ext z
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hz
      have h1 : (z : K) ∈ nonunitsIn ξ := ⟨z.2, fun h => hz ((hB.isU_iff z).mp h)⟩
      rw [hmax] at h1
      apply mem_ideal_span_of_mem_span
      rw [himg]
      exact h1
    · intro hz hu
      have h1 := coe_mem_span_of_mem_ideal_span hz
      rw [himg, ← hmax] at h1
      exact h1.2 ((hB.isU_iff z).mpr hu)
  have hirr : Irreducible (⟨t, ht⟩ : ξ) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hM
  have hxξ0 : (⟨x, hx⟩ : ξ) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hxξ0 hirr
  refine ⟨n, ?_⟩
  have hK : x * ((u : ξ) : K) = t ^ n := by
    have := congrArg Subtype.val hu
    simpa using this
  have hu0 : ((u : ξ) : K) ≠ 0 := fun h => by
    have := u.ne_zero
    exact this (Subtype.ext h)
  have e1 : x / t ^ n = (((u⁻¹ : ξˣ) : ξ) : K) := by
    rw [← hK]
    have : ((u : ξ) : K) * (((u⁻¹ : ξˣ) : ξ) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]
      rfl
    field_simp
    rw [mul_comm] at this
    rw [← this]
    ring
  rw [e1]
  exact (hB.isU_iff _).mpr (Units.isUnit _)
end
end GeneratedFaces
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
