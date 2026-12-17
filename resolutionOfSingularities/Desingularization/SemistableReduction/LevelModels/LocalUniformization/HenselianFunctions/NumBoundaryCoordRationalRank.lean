import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RationalRankOfSpecialization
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

theorem numBoundaryCoord_le_rationalRank_of_specialization : NumBoundaryCoordLeRationalRankOfSpecialization (X := X) (Y := Y) := by
  intro Z j hj hZ H₀ hG
  obtain ⟨hB, -, hΩ, hk, -⟩ := hZ
  have := hΩ; have := hk
  have hw : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω) := Or.inr hB.ground
  have hx : ∀ i, ∃ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, Z.Qb f = Z.R₁.x i := fun i =>
    AlgHom.mem_fieldRange.1 (mem_of_mem_ring Z.R₁ _ (Z.R₁.x_mem i).1)
  choose f hf using hx
  refine ⟨H₀ ∪ Finset.univ.image f, fun c ϑ hT hK => ?_⟩
  have hK0 : PreservesNormsOn Z H₀ ϑ := fun h hh => hK h (Finset.mem_union_left _ hh)
  have hnorm : ∀ i, normValuation Ω (ϑ (f i)) = normValuation Ω (Z.R₁.x i) := by
    intro i
    have := hK (f i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [normValuation_apply, normValuation_apply, ← hf i]; exact NNReal.eq (by simpa using this)
  have hE : Algebra.EssFiniteType k ϑ.fieldRange :=
    IsAffineModel.essFiniteType (isAffineModelImageGenerators Z H₀ hG ϑ hK0)
  have hb := (HenselianValuations.IndependentValuesResidues.bddAbove_valuesMulIndependent_residuesAlgebraicIndependent hw ϑ.fieldRange).1
  unfold rationalRank
  apply le_csSup hb
  refine ⟨fun i => ⟨ϑ (f i), AlgHom.mem_fieldRange.2 ⟨f i, rfl⟩⟩,
    (HenselianValuations.ValuationResidueField.valuesMulIndependent_restrictValuation_iff _ _).2 ⟨?_, ?_⟩⟩
  · intro i h0
    have h1 := hnorm i
    simp only at h0
    rw [h0, map_zero] at h1
    exact Z.R₁.valIndep.1 i ((map_eq_zero _).1 h1.symm)
  · intro e γ hγ he
    apply Z.R₁.valIndep.2 e γ hγ
    simpa [hnorm] using he

theorem rationalRankImageEq_of_le_numBoundaryCoord (hU2 : RationalRankLeNumBoundaryCoord (X := X) (Y := Y)) : RationalRankImageEq (X := X) (Y := Y) := by
  intro Z j hj hZ A₂ C₂' A₂' hC2 H₀ hG
  obtain ⟨H, hH⟩ := numBoundaryCoord_le_rationalRank_of_specialization Z j hj hZ H₀ hG
  refine ⟨H, fun c ϑ hT hK => le_antisymm ?_ (hH c ϑ hT hK)⟩
  exact (rationalRankOfSpecializationLeRationalRank Z j hj hZ A₂ C₂' A₂' hC2 c ϑ hT).trans (hU2 Z hZ)

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
