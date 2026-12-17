import Desingularization.LogResolution.StableChartRefinement.AdjoinVariablesDenominators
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

theorem exists_denominator_eq_unit_div_mul_monomial (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) :
    ∀ h ∈ H₀, ∃ β ∈ (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val, h * β ∈ (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val ∧
      ∃ ne ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ∃ de ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀),
        ‖Z.Qb ne‖ = 1 ∧ ‖Z.Qb de‖ = 1 ∧ ∃ α : Fin Z.R₁.r → ℤ, Z.Qb β = Z.Qb ne / Z.Qb de * ∏ j, Z.R₁.x j ^ α j := by
  intro h hh
  obtain ⟨b, hb, hmono, hbm⟩ := (hasMonomialDenominators_map_adjoinVars Z).2 (Z.Qb h) (mem_chart_of_mem_adjoin_image Z hG (Algebra.subset_adjoin ⟨h, Or.inr hh, rfl⟩))
  obtain ⟨β, hβ, rfl⟩ := Subalgebra.mem_map.1 hb
  obtain ⟨δ, hδ, hδe⟩ := Subalgebra.mem_map.1 hbm
  have hhβ : h * β = δ := inj Z.Qb (by rw [map_mul]; exact hδe.symm)
  obtain ⟨e, he, he1, α, heq⟩ := hmono
  obtain ⟨ne, hne, de, hde, hd1, rfl⟩ := exists_eq_div_of_mem_chart Z hG he
  have hn1 : ‖Z.Qb ne‖ = 1 := by
    have : ‖Z.Qb ne / Z.Qb de‖₊ = 1 := he1
    have h2 : ‖Z.Qb ne / Z.Qb de‖ = 1 := by simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) this
    rwa [norm_div, hd1, div_one] at h2
  exact ⟨β, hβ, hhβ ▸ hδ, ne, hne, de, hde, hn1, hd1, α, heq⟩

theorem isMonomial_apply_of_eq_unit_div_mul_monomial (Z : GaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : IsImageCenterChart Z H₀ ϑ C') (hX : HasTransportedParams Z ϑ C') {β ne de : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hne : ne ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))
    (hde : de ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) (hn1 : ‖ϑ ne‖ = 1) (hd1 : ‖ϑ de‖ = 1)
    (α : Fin Z.R₁.r → ℤ) (heq : Z.Qb β = Z.Qb ne / Z.Qb de * ∏ j, Z.R₁.x j ^ α j) : C'.IsMonomial (ϑ β) := by
  obtain ⟨hr, hx⟩ := hX
  choose f hf using hx
  have hprod : ∏ j, Z.R₁.x j ^ α j = Z.Qb (∏ i, f i ^ α (Fin.cast hr i)) := by
    rw [map_prod]
    simp only [map_zpow₀, (hf _).1]
    exact (Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)).symm
  have hβ : β = ne / de * ∏ i, f i ^ α (Fin.cast hr i) := by
    apply inj Z.Qb; rw [heq, hprod, map_mul, map_div₀]
  refine ⟨ϑ (ne / de), apply_div_mem_centerRing_of_norm_eq_one Z hR hne hde hd1, ?_, fun i => α (Fin.cast hr i), ?_⟩
  · rw [normValuation_apply]; apply NNReal.eq; simp [map_div₀, hn1, hd1]
  · rw [hβ, map_mul, map_prod]; simp only [map_zpow₀, (hf _).2]

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
