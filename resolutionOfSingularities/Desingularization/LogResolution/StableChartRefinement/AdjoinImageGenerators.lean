import Desingularization.LogResolution.StableChartRefinement.ChartGenerators
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem adjoin_image_eq_map {L : IntermediateField k Ω} (H₀ : Set L) (φ : L →ₐ[k] Ω) :
    Algebra.adjoin k ((fun f => φ f) '' H₀) = (Algebra.adjoin k H₀).map φ := by
  rw [AlgHom.map_adjoin]

theorem exists_apply_eq_of_mem_adjoin_image {L : IntermediateField k Ω} {H₀ : Set L} {φ : L →ₐ[k] Ω} {z : Ω}
    (hz : z ∈ Algebra.adjoin k ((fun f => φ f) '' H₀)) : ∃ z' ∈ Algebra.adjoin k H₀, φ z' = z := by
  rw [adjoin_image_eq_map] at hz
  exact Subalgebra.mem_map.1 hz

theorem apply_mem_adjoin_image {L : IntermediateField k Ω} {H₀ : Set L} (φ : L →ₐ[k] Ω) {z' : L}
    (hz : z' ∈ Algebra.adjoin k H₀) : φ z' ∈ Algebra.adjoin k ((fun f => φ f) '' H₀) := by
  rw [adjoin_image_eq_map]
  exact Subalgebra.mem_map.2 ⟨z', hz, rfl⟩

theorem mem_chart_of_mem_adjoin_image (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) {f : Ω}
    (hf : f ∈ Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) : f ∈ Z.R₁.R := by
  have h : f ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) :=
    mem_centerLocalization_of_mem hf
  rw [← hG] at h
  exact h

theorem ground_mem_adjoinTuple (Z : GaussExtension Y) : ∀ c ∈ κg, c ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun c hc =>
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_left : K ≤ _) (X.mem_of_mem_ground c hc))

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
