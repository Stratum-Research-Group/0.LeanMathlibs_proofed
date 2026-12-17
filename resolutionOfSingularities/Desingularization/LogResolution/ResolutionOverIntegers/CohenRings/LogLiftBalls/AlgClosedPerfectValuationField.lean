import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.SeminormValuationEmbedding
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField

universe u

theorem existsAlgClosedPerfectValuationField (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (Λ : Type u) :
    ExistsAlgClosedPerfectValuationField p κ Λ := by
  obtain ⟨κ', _, _, _, _, hE⟩ := existsHahnEmbedding.{u} (PerfectClosure κ p)
  have : CharP κ' p :=
    charP_of_injective_algebraMap (algebraMap (PerfectClosure κ p) κ').injective p
  have : CharP (Desingularization.AbsorbingWords.RealHahnSeries κ') p := instCharPHahnField p
  let M := MvPolynomial (Set Λ) (Desingularization.AbsorbingWords.RealHahnSeries κ')
  let L := AlgebraicClosure (FractionRing M)
  have : CharP (FractionRing M) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective M (FractionRing M)) p
  have : CharP L p :=
    charP_of_injective_algebraMap (algebraMap (FractionRing M) L).injective p
  let ι : κ' →+* L := ((algebraMap (FractionRing M) L).comp (algebraMap M (FractionRing M))).comp
    ((MvPolynomial.C : Desingularization.AbsorbingWords.RealHahnSeries κ' →+* M).comp Desingularization.AbsorbingWords.RealHahnSeries.C)
  have hcard : Cardinal.mk Λ < Cardinal.mk L := by
    refine (Cardinal.cantor (Cardinal.mk Λ)).trans_le ?_
    rw [← Cardinal.mk_set]
    refine Cardinal.mk_le_of_injective (f := fun s : Set Λ =>
      algebraMap (FractionRing M) L (algebraMap M (FractionRing M) (MvPolynomial.X s))) ?_
    intro a b hab
    exact MvPolynomial.X_injective ((IsFractionRing.injective M (FractionRing M))
      ((algebraMap (FractionRing M) L).injective hab))
  exact ⟨ClosedUnitBall L, inferInstance, instCharPClosedUnitBall p, instPerfectRingClosedUnitBall p, perfectCompleteValuation p, monicPolynomialsHaveRoots p,
    boundedSeminormsArePullbacks_of_exists_valuationEmbedding (L := L) hE ι, hcard.trans_le (card_le_card_resClasses p)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
