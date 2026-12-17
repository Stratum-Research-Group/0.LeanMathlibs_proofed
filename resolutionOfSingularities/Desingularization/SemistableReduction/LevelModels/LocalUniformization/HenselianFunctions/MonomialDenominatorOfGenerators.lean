import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialDenominatorsAdjoinVars
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem exists_monomialDenominator_of_mem_generators (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀) :
    ∀ h ∈ H₀, ∃ β ∈ (adjoinVars Z).comap ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))), h * β ∈ (adjoinVars Z).comap ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) ∧
      ∃ ne ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)), ∃ de ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)),
        ‖Z.Qb ne‖ = 1 ∧ ‖Z.Qb de‖ = 1 ∧ ∃ γ : k, γ ≠ 0 ∧ ∃ α : Fin Z.R₁.r → ℤ, Z.Qb β = algebraMap k Ω γ * (Z.Qb ne / Z.Qb de) * ∏ j, Z.R₁.x j ^ α j := by
  intro h hh
  obtain ⟨b, hb, hmono, hbm⟩ := (hasMonomialDenominatorsOver_map_adjoinVars Z).2 (Z.Qb h) (mem_ring_of_mem_adjoin_image Z hG (Algebra.subset_adjoin ⟨h, hh, rfl⟩))
  obtain ⟨β, hβ, rfl⟩ := Subalgebra.mem_map.1 hb
  obtain ⟨δ, hδ, hδe⟩ := Subalgebra.mem_map.1 hbm
  have hhβ : h * β = δ := inj Z.Qb (by rw [map_mul]; exact hδe.symm)
  obtain ⟨γ, hγ, e, he, he1, α, heq⟩ := hmono
  obtain ⟨ne, hne, de, hde, hd1, rfl⟩ := exists_eq_div_of_mem_ring Z hG he
  have hn1 : ‖Z.Qb ne‖ = 1 := by
    have : ‖Z.Qb ne / Z.Qb de‖₊ = 1 := he1
    have h2 : ‖Z.Qb ne / Z.Qb de‖ = 1 := by simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) this
    rwa [norm_div, hd1, div_one] at h2
  exact ⟨β, hβ, hhβ ▸ hδ, ne, hne, de, hde, hn1, hd1, γ, hγ, α, heq⟩

theorem isMonomial_map_of_eq_mul_prod (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} (hR : ChartRingEqLocalizationOfImage Z H₀ ϑ C') (hX : BoundaryCoordEqImage Z ϑ C') {β ne de : adjoinParams (adjoinParams K ![Y.u]) Z.b}
    (hne : ne ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b)))
    (hde : de ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b))) (hn1 : ‖ϑ ne‖ = 1) (hd1 : ‖ϑ de‖ = 1)
    (γ : k) (hγ : γ ≠ 0) (α : Fin Z.R₁.r → ℤ)
    (heq : Z.Qb β = algebraMap k Ω γ * (Z.Qb ne / Z.Qb de) * ∏ j, Z.R₁.x j ^ α j) : C'.IsMonomial (ϑ β) := by
  obtain ⟨hr, hx⟩ := hX
  choose f hf using hx
  have hprod : ∏ j, Z.R₁.x j ^ α j = Z.Qb (∏ i, f i ^ α (Fin.cast hr i)) := by
    rw [map_prod]
    simp only [map_zpow₀, (hf _).1]
    exact (Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)).symm
  have hβ : β = algebraMap k _ γ * (ne / de) * ∏ i, f i ^ α (Fin.cast hr i) := by
    apply inj Z.Qb; rw [heq, hprod, map_mul, map_mul, map_div₀, AlgHom.commutes]
  refine ⟨γ, hγ, ϑ (ne / de), map_div_mem_ring_of_norm_eq_one Z hR hne hde hd1, ?_, fun i => α (Fin.cast hr i), ?_⟩
  · rw [normValuation_apply]; apply NNReal.eq; simp [map_div₀, hn1, hd1]
  · rw [hβ, map_mul, map_mul, AlgHom.commutes, map_prod]; simp only [map_zpow₀, (hf _).2]

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
