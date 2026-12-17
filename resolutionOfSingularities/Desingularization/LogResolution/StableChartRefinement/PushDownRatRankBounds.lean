import Desingularization.LogResolution.StableChartRefinement.PushDownRatRankLe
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

theorem pushDown_ratRank_lowerBound : PushedRatRankLowerBound (X := X) (Y := Y) := by
  intro Z j hj hZ H₀ hG
  obtain ⟨hB, hc, hΩ, hk, -⟩ := id hZ
  have := hΩ; have := hk
  obtain ⟨A₂, hA₂, hC₂⟩ := X.secondChart_isCenterOfFiniteType
  obtain ⟨C₂', A₂', hP⟩ := productChartExists Z hB hc hΩ hk A₂ hA₂ hC₂
  have hx : ∀ i, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = Z.R₁.x i := fun i =>
    AlgHom.mem_fieldRange.1 (mem_of_mem_centerRing Z.R₁ _ (Z.R₁.x_mem i).1)
  choose f hf using hx
  refine ⟨H₀ ∪ Finset.univ.image f, fun c ϑ hT hK => ?_⟩
  have hnorm : ∀ i, normValuation Ω (ϑ (f i)) = normValuation Ω (Z.R₁.x i) := by
    intro i
    have := hK (f i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [← hf i]; exact NNReal.eq (by simpa using this)
  have hb : BddAbove {m | ∃ x : Fin m → ϑ.fieldRange, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) x} :=
    ⟨_, fun m ⟨y, hy⟩ => Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.le_of_monomialValuesSpan C₂'.valIndep.1 (monomialValuesSpan_of_isSpecialisationAt Z j hj hZ hA₂ hC₂ hP hT) y hy⟩
  unfold Desingularization.rationalRank
  apply le_csSup hb
  refine ⟨fun i => ⟨ϑ (f i), AlgHom.mem_fieldRange.2 ⟨f i, rfl⟩⟩, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff _).2 ⟨?_, ?_⟩⟩
  · intro i h0
    have h1 := hnorm i
    simp only at h0
    rw [h0, map_zero] at h1
    exact Z.R₁.valIndep.1 i ((map_eq_zero _).1 h1.symm)
  · intro e he
    apply Z.R₁.valIndep.2 e
    simpa [hnorm] using he

theorem pushDown_ratRank_eq_of_ratRankAdjoinLe (hU2 : RatRankAdjoinLe (X := X) (Y := Y)) : PushedRatRankEq (X := X) (Y := Y) := by
  intro Z j hj hZ A₂ C₂' A₂' hC2 H₀ hG
  obtain ⟨H, hH⟩ := pushDown_ratRank_lowerBound Z j hj hZ H₀ hG
  refine ⟨H, fun c ϑ hT hK => le_antisymm ?_ (hH c ϑ hT hK)⟩
  exact (pushDown_ratRank_le_ratRank Z j hj hZ A₂ C₂' A₂' hC2 c ϑ hT).trans (hU2 Z hZ)

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
