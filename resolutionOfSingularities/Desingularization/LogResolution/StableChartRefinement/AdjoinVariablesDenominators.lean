import Desingularization.LogResolution.StableChartRefinement.ChartQuotients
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

theorem hasMonomialDenominators_map_adjoinVars (Z : GaussExtension Y) :
    Z.R₁.HasMonomialDenominators (((adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb) := by
  have h := Z.den
  have hA : adjoinVars Z = Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) := by
    show Z.A₁ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z)) = _
    rw [range_variables]
  rw [hA]
  exact h

theorem exists_finset_adjoinVars_le_adjoin_groundUnion (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) : ∃ T : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b),
    (adjoinVars Z).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val ≤ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg T) ∧
    ∀ t ∈ T, (t : Ω) ∈ adjoinVars Z := by
  have hA := (isAffineModel_adjoinVars hB Z).1
  obtain ⟨s, hs⟩ := hA.exists_finset_eq_adjoin_union
  have hsA : ∀ y ∈ s, y ∈ adjoinVars Z := fun y hy => by
    rw [hs]
    exact Algebra.subset_adjoin (Or.inr hy)
  have hmem : ∀ y ∈ s, ∃ t : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (t : Ω) = y :=
    fun y hy => ⟨⟨y, hA.le_toSubalgebra (hsA y hy)⟩, rfl⟩
  choose! t ht using hmem
  refine ⟨s.image t, ?_, ?_⟩
  · have hle : adjoinVars Z ≤
        (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg (s.image t))).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
      rw [hs]
      apply Algebra.adjoin_le
      rintro y (hy | hy)
      · exact Subalgebra.mem_map.2 ⟨⟨y, ground_mem_adjoinTuple Z y hy⟩, Algebra.subset_adjoin (Or.inl hy), rfl⟩
      · exact Subalgebra.mem_map.2
          ⟨t y, Algebra.subset_adjoin (Or.inr (Finset.mem_image_of_mem _ hy)), ht y hy⟩
    intro d hd
    obtain ⟨z, hz, hzd⟩ := Subalgebra.mem_map.1 (hle hd)
    have hzd' : z = d := Subtype.ext hzd
    rw [← hzd']
    exact hz
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rw [ht y hy]
    exact hsA y hy

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
