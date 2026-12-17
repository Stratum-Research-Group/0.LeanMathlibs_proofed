import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SliceStrictNormalCrossings
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
universe u

section
variable {k K K' : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  [Field K'] [Algebra k K'] [FaithfulSMul k K']

def composite (η : Subalgebra k K) (ρ : η →ₐ[k] K') (O' : Subalgebra k K') : Subalgebra k K := (O'.comap ρ).map η.val

lemma mem_composite {η : Subalgebra k K} {ρ : η →ₐ[k] K'} {O' : Subalgebra k K'} {z : K} :
    z ∈ composite η ρ O' ↔ ∃ h : z ∈ η, ρ ⟨z, h⟩ ∈ O' := by
  simp only [composite, Subalgebra.mem_map, Subalgebra.mem_comap, Subalgebra.coe_val]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  · rintro ⟨h, hz⟩
    exact ⟨⟨z, h⟩, hz, rfl⟩

lemma apply_inv_of_isUnitIn {η : Subalgebra k K} (ρ : η →ₐ[k] K') {z : K} (hz : IsUnitIn η z) :
    ρ ⟨z⁻¹, hz.2.2⟩ = (ρ ⟨z, hz.1⟩)⁻¹ := by
  have h : (⟨z, hz.1⟩ : η) * ⟨z⁻¹, hz.2.2⟩ = 1 :=
    Subtype.ext (by simp [mul_inv_cancel₀ hz.2.1])
  have h2 : ρ ⟨z, hz.1⟩ * ρ ⟨z⁻¹, hz.2.2⟩ = 1 := by
    rw [← map_mul, h, map_one]
  exact eq_inv_of_mul_eq_one_right h2

lemma isValuationSubalgebra_composite {η : Subalgebra k K} (hη : IsValuationSubalgebra η) (ρ : η →ₐ[k] K')
    (hker : ∀ z : η, ρ z = 0 ↔ ¬ IsUnitIn η (z : K)) {O' : Subalgebra k K'} (hO' : IsValuationSubalgebra O') : IsValuationSubalgebra (composite η ρ O') := by
  have key : ∀ w ∈ η, w ∈ composite η ρ O' ∨ w⁻¹ ∈ composite η ρ O' := by
    intro w hw
    by_cases hu : IsUnitIn η w
    · rcases hO' (ρ ⟨w, hw⟩) with h | h
      · exact Or.inl (mem_composite.2 ⟨hw, h⟩)
      · right
        refine mem_composite.2 ⟨hu.2.2, ?_⟩
        rw [apply_inv_of_isUnitIn ρ hu]
        exact h
    · left
      refine mem_composite.2 ⟨hw, ?_⟩
      rw [(hker ⟨w, hw⟩).2 hu]
      exact zero_mem _
  intro z
  rcases hη z with h | h
  · exact key z h
  · rcases key _ h with h' | h'
    · exact Or.inr h'
    · rw [inv_inv] at h'
      exact Or.inl h'

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
