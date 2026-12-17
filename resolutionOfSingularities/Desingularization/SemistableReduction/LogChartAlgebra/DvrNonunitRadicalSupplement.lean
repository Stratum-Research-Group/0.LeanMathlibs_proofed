import Desingularization.SemistableReduction.LogChartAlgebra.StratumRadicals
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadical
import Desingularization.Statements

open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
namespace BoundaryComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_isU_div_pow_of_nonU_eq_spanIn (hB : SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} [IsDiscreteValuationRing ξ] {t : K} (ht : t ∈ ξ)
    (hmax : _root_.Desingularization.LogRegularModels.nonUnits ξ = _root_.Desingularization.LogRegularModels.spanIn ξ {t}) {x : K} (hx : x ∈ ξ) (hx0 : x ≠ 0) : ∃ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn ξ (x / t ^ n) := by
  have himg : ((↑) '' ({⟨t, ht⟩} : Set ξ) : Set K) = {t} := by simp
  have hM : IsLocalRing.maximalIdeal ξ = Ideal.span {(⟨t, ht⟩ : ξ)} := by
    ext z
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hz
      have h1 : (z : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := ⟨z.2, fun h => hz ((hB.isU_iff z).mp h)⟩
      rw [hmax] at h1
      apply mem_ideal_span_of_mem_spanIn; rw [himg]; exact h1
    · intro hz hu
      have h1 := coe_mem_spanIn_image_of_mem_span hz
      rw [himg, ← hmax] at h1
      exact h1.2 ((hB.isU_iff z).mpr hu)
  have hirr : Irreducible (⟨t, ht⟩ : ξ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hM
  have hxξ0 : (⟨x, hx⟩ : ξ) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hxξ0 hirr
  refine ⟨n, ?_⟩
  have hK : x * ((u : ξ) : K) = t ^ n := by
    have := congrArg Subtype.val hu; simpa using this
  have hu0 : ((u : ξ) : K) ≠ 0 := fun h => by
    have := u.ne_zero; exact this (Subtype.ext h)
  have e1 : x / t ^ n = (((u⁻¹ : ξˣ) : ξ) : K) := by
    rw [← hK]
    have : ((u : ξ) : K) * (((u⁻¹ : ξˣ) : ξ) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    field_simp
    rw [mul_comm] at this; rw [← this]; ring
  rw [e1]; exact (hB.isU_iff _).mpr (Units.isUnit _)
end
end BoundaryComponents
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution

