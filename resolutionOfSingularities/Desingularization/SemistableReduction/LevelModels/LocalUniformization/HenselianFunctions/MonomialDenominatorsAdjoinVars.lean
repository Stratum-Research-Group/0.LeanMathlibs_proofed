import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialDivisions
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

theorem hasMonomialDenominatorsOver_map_adjoinVars (Z : LaterGaussExtension Y) :
    Z.R₁.HasMonomialDenominatorsOver (((adjoinVars Z).comap ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Z.Qb)) := by
  have h := Z.den
  have hA : adjoinVars Z = Z.A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range Z.b)) := by
    show Z.A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z)) = _
    rw [range_variables]
  rw [hA]
  exact h

theorem exists_finset_adjoinVars_le_adjoin (hB : IsLargeExtension k Ω) (Z : LaterGaussExtension Y) : ∃ T : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b),
    (adjoinVars Z).comap ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) ≤ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (T : Set _) ∧
    ∀ t ∈ T, (t : Ω) ∈ adjoinVars Z := by
  obtain ⟨⟨s, hs⟩, -, hfrac⟩ := (isAffineModel_adjoinVars hB Z).1
  have hmem : ∀ y ∈ s, ∃ t : adjoinParams (adjoinParams K ![Y.u]) Z.b, (t : Ω) = y := by
    intro y hy
    have hy' : y ∈ adjoinVars Z := hs ▸ Algebra.subset_adjoin hy
    exact ⟨⟨y, (hfrac y).2 ⟨y, hy', 1, one_mem _, by simp⟩⟩, rfl⟩
  choose! t ht using hmem
  refine ⟨s.image t, ?_, ?_⟩
  · have hle : adjoinVars Z ≤ (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((s.image t : Finset _) : Set (adjoinParams (adjoinParams K ![Y.u]) Z.b))).map
        ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) := by
      rw [← hs]
      apply Algebra.adjoin_le
      intro y hy
      exact Subalgebra.mem_map.2 ⟨t y, Algebra.subset_adjoin (by simp; exact ⟨y, hy, rfl⟩), ht y hy⟩
    intro d hd
    obtain ⟨z, hz, hzd⟩ := Subalgebra.mem_map.1 (hle hd)
    have hzd' : z = d := Subtype.ext hzd
    rw [← hzd']
    exact hz
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rw [ht y hy, ← hs]
    exact Algebra.subset_adjoin hy

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
