import Desingularization.LogResolution.ContractionFlows.IntegralCoefficients
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem quotientStableUnderBaseChange_of_charP {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : QuotientStableUnderBaseChange k p := by
  intro j P _ _ _ w E hP hq
  obtain ⟨hw, hjac, ⟨d, bas, hbas, hspan, hiso⟩, ⟨e, c0, hc1, hrad⟩⟩ := hq
  have hi : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := E.iso
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E.Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete E.big.sph
  refine ⟨fun m => ⟨Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.hasIntegralCoeffs_map _ hi (hw m).1,
    by rw [constantCoeff_map, (hw m).2, map_zero]⟩, ?_,
    ⟨d, fun k => map (E.i : P →+* E.Q) (bas k), fun k => Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.hasIntegralCoeffs_map _ hi (hbas k),
      MonomialSubstitution.exists_sum_subst_map_eq_of_hasBoundedCoeffs _ hi hw hspan hiso hc1 hrad,
      MonomialSubstitution.supNorm_le_supNorm_sum_subst_map_mul _ hi hP.sph hP.onto hw hbas hiso⟩,
    ⟨e, c0, hc1, MonomialSubstitution.exists_supNorm_pow_sub_subst_map_le _ hi hP.sph hP.onto hw hbas hspan hiso hc1 hrad⟩⟩
  rw [← Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.map_jacobian]
  refine ⟨?_, fun I => ?_⟩
  · rw [constantCoeff_map]
    exact fun h0 => hjac.1 ((map_eq_zero_iff _ (E.i : P →+* E.Q).injective).1 h0)
  · rw [coeff_map, constantCoeff_map, hi, hi]
    exact hjac.2 I

end Desingularization.LogResolution.ArtinSchreierFlows
