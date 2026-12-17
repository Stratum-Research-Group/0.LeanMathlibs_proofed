import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ProductChartEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.KunzRegularityCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisKaehlerDifferential
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isRegularRing_quotient_span_of_isPBasisOfRing {B : Type u} [CommRing B] [IsNoetherianRing B] [CharP B p] {n : ℕ} {x : Fin n → B}
    (h : IsPBasisOfRing p x) (i : Fin n) : IsRegularRing (B ⧸ Ideal.span {x i}) := by
  classical
  have hq := PBasisCoefficients.isPBasisOfRing_quotient_span h {i} (Fintype.equivFin {j // j ∉ ({i} : Finset (Fin n))}).symm
  rw [Finset.coe_singleton, Set.image_singleton] at hq
  rcases subsingleton_or_nontrivial (B ⧸ Ideal.span {x i}) with hs | hs
  · exact ⟨fun P hP => absurd (Subsingleton.elim P ⊤) hP.ne_top⟩
  · haveI : CharP (B ⧸ Ideal.span {x i}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
      (by rw [← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero, map_zero])
    exact ⟨fun P _ => FlatnessAndRegularity.kunzRegularity p _ _ _ hq P⟩

theorem tiltCoordPrimeOrUnitOnProductChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.TiltCoordPrimeOrUnitOnProductChart Vp Λ kb := by
  intro red mt t KV _ _ l FV TD ek CD KY _ _ ib N1 β h hind hh0 hh R hR k
  have hXk : (CD.xbD (CD.P.σ.symm (Sum.inl k)) : TD.Kb) = TD.tiltCoord k :=
    (ChartCoordinates.coordinates_compatible CD).1 k
  haveI : CharP CD.D.Rb p := charP_of_injective_algebraMap (algebraMap kb _).injective _
  haveI : Algebra.FiniteType kb CD.D.Rb := (Subalgebra.fg_iff_finiteType _).1 (tiltAffineRing_fg_and_exists_eq_div CD).1
  haveI : IsNoetherianRing CD.D.Rb := Algebra.FiniteType.isNoetherianRing kb _
  obtain ⟨Dd, hD⟩ := MixedTaylorPresentation.PBasisKaehler.exists_dual_derivations_of_isPBasisOfRing p _ CD.pb
  have key := PrimeCoordinates.prime_or_isUnit_of_mem_spec_productChart ib CD.D.Rb β h hind hh0 hh _
    (isRegularRing_quotient_span_of_isPBasisOfRing CD.pb (CD.P.σ.symm (Sum.inl k))) (fun h0 => by
      have h1 := hD (CD.P.σ.symm (Sum.inl k)) (CD.P.σ.symm (Sum.inl k))
      rw [show CD.xbD (CD.P.σ.symm (Sum.inl k)) = 0 from Subtype.ext h0, map_zero,
        if_pos rfl] at h1
      exact zero_ne_one h1) R hR
  rw [hXk] at key
  exact key

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
