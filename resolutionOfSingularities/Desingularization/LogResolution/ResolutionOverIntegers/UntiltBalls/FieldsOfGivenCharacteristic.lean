import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupportQuotientValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HahnSeriesUnitBall

namespace HahnSeriesUnitBall

theorem single_one_injective (κ : Type) [Field κ] :
    Function.Injective fun r : ℝ => Desingularization.AbsorbingWords.RealHahnSeries.single r (1 : κ) := by
  intro r s h
  by_contra hne
  have h1 := congrArg (fun x : Desingularization.AbsorbingWords.RealHahnSeries κ => x.coeff r) h
  simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_same] at h1
  rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_of_ne hne] at h1
  exact one_ne_zero h1

theorem aleph0_lt_mk_algebraicClosure (κ : Type) [Field κ] :
    Cardinal.aleph0 < Cardinal.mk (AlgebraicClosure (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
  have hinj : Function.Injective fun r : ℝ =>
      algebraMap (Desingularization.AbsorbingWords.RealHahnSeries κ) (AlgebraicClosure (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.RealHahnSeries.single r 1) :=
    (algebraMap (Desingularization.AbsorbingWords.RealHahnSeries κ) (AlgebraicClosure (Desingularization.AbsorbingWords.RealHahnSeries κ))).injective.comp (single_one_injective κ)
  exact (Cardinal.mk_real ▸ Cardinal.aleph0_lt_continuum).trans_le
    (Cardinal.mk_le_of_injective hinj)

end HahnSeriesUnitBall

theorem existsAlgClosedPerfectUncountable (p : ℕ) [Fact p.Prime] : ExistsAlgClosedPerfectUncountable p := by
  obtain ⟨κ, _, _, _, _, hE⟩ := existsHahnEmbedding.{0} (ZMod p)
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap (ZMod p) κ).injective p
  have : CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) p := instCharPField p
  let L := AlgebraicClosure (Desingularization.AbsorbingWords.RealHahnSeries κ)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (Desingularization.AbsorbingWords.RealHahnSeries κ) L).injective p
  exact ⟨UnitBall L, inferInstance, instCharPUnitBall p, instPerfectRingUnitBall p, unitBallValued p, monicPolynomialsHaveRoots_unitBallValued p,
    of_forall_finite_trdeg_exists_isometry (L := L) hE ((algebraMap (Desingularization.AbsorbingWords.RealHahnSeries κ) L).comp Desingularization.AbsorbingWords.RealHahnSeries.C), mk_resClasses_uncountable p (aleph0_lt_mk_algebraicClosure κ)⟩

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
