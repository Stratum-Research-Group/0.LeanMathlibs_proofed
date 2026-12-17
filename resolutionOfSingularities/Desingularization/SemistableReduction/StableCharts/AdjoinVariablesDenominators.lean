import Desingularization.SemistableReduction.StableCharts.MonomialQuotientsInChart
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem hasMonomialDenominatorsOver_map_adjoinVars (Z : LaterGaussExtension Y) :
    Z.R₁.HasMonomialDenominatorsOver (((adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb) := by
  have h := Z.den
  have hA : adjoinVars Z = Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) := by
    show Z.A₁ ⊔ Algebra.adjoin k (Set.range (parameterAndGaussVariables Z)) = _
    rw [range_variables]
  rw [hA]
  exact h

theorem exists_finset_adjoin_ge_adjoinVars (hB : LargeField k Ω) (Z : LaterGaussExtension Y) : ∃ T : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
    (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val ≤ Algebra.adjoin k (T : Set _) ∧
    ∀ t ∈ T, (t : Ω) ∈ adjoinVars Z := by
  obtain ⟨⟨s, hs⟩, -, hfrac⟩ := (isAffineModel_adjoinVars hB Z).1
  have hmem : ∀ y ∈ s, ∃ t : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (t : Ω) = y := by
    intro y hy
    have hy' : y ∈ adjoinVars Z := hs ▸ Algebra.subset_adjoin hy
    exact ⟨⟨y, (hfrac y).2 ⟨y, hy', 1, one_mem _, by simp⟩⟩, rfl⟩
  choose! t ht using hmem
  refine ⟨s.image t, ?_, ?_⟩
  · have hle : adjoinVars Z ≤ (Algebra.adjoin k ((s.image t : Finset _) : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))).map
        (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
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

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
