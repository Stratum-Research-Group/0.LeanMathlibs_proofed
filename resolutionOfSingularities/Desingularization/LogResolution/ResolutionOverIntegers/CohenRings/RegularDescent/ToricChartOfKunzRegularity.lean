import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ToricChartOfNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftAtBoundaryPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem existsZariskiChartAway (Λ : Type u) [CommRing Λ] : ExistsZariskiChartAway Λ := by
  intro _ K _ _ _ p _ π U c f hf0
  let _ : Algebra c.A (away c.A (f : K)) :=
    (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away c.A (f : K))).toRingHom.toAlgebra
  have : IsLocalization.Away f (away c.A (f : K)) := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.isLocalization_away f.2 hf0
  obtain ⟨S1, _, C1, E1, θ1, hxs, hα, ht, hE1⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.exists_chartOfAffine_away_ringHom (Fact.out : p.Prime) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian c.C c.fch f
      (away c.A (f : K))
  let xA' : Fin c.n → away c.A (f : K) := fun i => algebraMap c.A (away c.A (f : K)) (c.xA i)
  have hX : algebraMap c.A (away c.A (f : K)) (∏ i, c.xA i ^ c.C.α i) = ∏ i, xA' i ^ C1.α i := by
    rw [hα, map_prod]; simp only [map_pow, xA']
  have hI : Ideal.span {algebraMap c.A (away c.A (f : K)) (∏ i, c.xA i ^ c.C.α i)} =
      Ideal.span {∏ i, xA' i ^ C1.α i} := by rw [hX]
  have hK : ((∏ i, xA' i ^ C1.α i : away c.A (f : K)) : K) =
      ((∏ i, c.xA i ^ c.C.α i : c.A) : K) := by
    rw [← hX]; rfl
  have hch := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away c.chart f.2 hf0
  refine ⟨{ n := c.n, S := S1, C := C1, A := away c.A (f : K), chart := hch.1,
            sub := fun R hR => c.sub (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away f.2 hf0 hR).1,
            xA := xA', fch := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.ChartIdealCongruence.congrIdeal E1 hI,
            hx := fun i => ?_, pi := fun R hR => ?_ }, Equiv.refl _, rfl, fun i => rfl,
            fun i => ?_, fun i => ?_⟩
  · show E1.ι (algebraMap c.A (away c.A (f : K)) (c.xA i)) = _
    rw [hE1 (c.xA i) (c.C.coord i) (c.hx i).symm, ht i]
  · rw [c.pi R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away f.2 hf0 hR).1, hK]
  · show i ∈ C1.xs ↔ i ∈ c.C.xs
    rw [hxs]
  · show C1.α i = c.C.α i
    rw [hα]

theorem existsToricChartOfNormalizedBlowup_of_kunzRegularity (k : Type u) [CommRing k] [IsLocalRing k] (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftExists.{u} p) (hLocalTilt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.LocalTiltExists k)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisOfRegularLocalRing.{u} p)
    (hPBasisSpreadsOut : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisSpreadsOut.{u} p)
    (hReg : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p)
    (hP1 : ∀ [IsNoetherianRing k], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.LaurentMonomialUnits.DivisorOfMonomialEqUnitMulMonomial k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k :=
  existsToricChartOfNormalizedBlowup_of_localTilt_of_zariskiChartAway k hFN hFL hLocalTilt hK2 hPBasisSpreadsOut hReg (existsZariskiChartAway k) hP1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LaurentMonomialCharts
