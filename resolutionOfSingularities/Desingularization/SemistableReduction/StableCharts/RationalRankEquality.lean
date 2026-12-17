import Desingularization.SemistableReduction.StableCharts.RationalRankImageBound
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

theorem leRatRankImage : LeRatRankImage (X := X) (Y := Y) := by
  intro Z j hj hZ H₀ hG
  obtain ⟨hB, -, hΩ, hk, -⟩ := hZ
  have := hΩ
  have := hk
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := NormValuation.isTrivialOnBase_of_largeField hB
  have hx : ∀ i, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = Z.R₁.x i := fun i =>
    AlgHom.mem_fieldRange.1 (mem_of_mem_localRing Z.R₁ _ (Z.R₁.x_mem i).1)
  choose f hf using hx
  refine ⟨H₀ ∪ Finset.univ.image f, fun c ϑ hT hK => ?_⟩
  have hK0 : PreservesNorms Z H₀ ϑ := fun h hh => hK h (Finset.mem_union_left _ hh)
  have hnorm : ∀ i, normValuation Ω (ϑ (f i)) = normValuation Ω (Z.R₁.x i) := by
    intro i
    have := hK (f i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [normValuation_eq_nnnorm, normValuation_eq_nnnorm, ← hf i]
    exact NNReal.eq (by simpa using this)
  have hE : Algebra.EssFiniteType k ϑ.fieldRange :=
    IsAffineModel.essFiniteType (isAffineModelAdjoinImageOfPreservesNorms Z H₀ hG ϑ hK0)
  have hb := (ImmediateExtensions.AbhyankarIndependence.bddAbove_card_independentValues_and_residues hw ϑ.fieldRange).1
  unfold Desingularization.rationalRank
  apply le_csSup hb
  refine ⟨fun i => ⟨ϑ (f i), AlgHom.mem_fieldRange.2 ⟨f i, rfl⟩⟩,
    (ImmediateExtensions.ValuationSubalgebraRanks.multiplicativelyIndependentValues_restrict_iff _ _).2 ⟨?_, ?_⟩⟩
  · intro i h0
    have h1 := hnorm i
    simp only at h0
    rw [h0, map_zero] at h1
    exact Z.R₁.valIndep.1 i ((map_eq_zero _).1 h1.symm)
  · intro e he
    apply Z.R₁.valIndep.2 e
    simpa [hnorm] using he

theorem ratRankEq_of_ratRankAdjoinLe (hU2 : RatRankAdjoinLe (X := X) (Y := Y)) : RatRankEq (X := X) (Y := Y) := by
  intro Z j hj hZ A₂ C₂' A₂' hC2 H₀ hG
  obtain ⟨H, hH⟩ := leRatRankImage Z j hj hZ H₀ hG
  refine ⟨H, fun c ϑ hT hK => le_antisymm ?_ (hH c ϑ hT hK)⟩
  exact (ratRankImageLe Z j hj hZ A₂ C₂' A₂' hC2 c ϑ hT).trans (hU2 Z hZ)

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
