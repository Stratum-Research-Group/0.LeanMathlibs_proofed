import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LocalizedToricChartStableNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
universe u

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.closedMoveSup_const_of_admissibleIdealMonomialGeneratorsAway [IsLocalRing k] (hX : ChartPointExtendsAlongChartMap.{u}) (hTC : ExistsLocalizedToricChartOfBlowupOverBase k) (hTS : HomogeneousEqSumLaurentMonomials k) (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k)
    (hCJ : AdmissibleIdealMonomialGeneratorsAway k) (hZL : ClosedMoveOfLiftInBall k) (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) :
    ClosedMoveSupremum.ClosedMoveSupLeOfSameImage k := by
  classical
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hW hAC hCy F₀ N l X' hb hbig J hJ w hw P P' hP hP'
  obtain ⟨-, -, R, ⟨hRX, h1R⟩, hcR⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.mem_boundaryTube_of_mem_space X'.F hw
  have h1R' : (1 : K') ∉ X'.F.π R := by
    rwa [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.pullback_space_eq X'.F X'.F.idl hRX] at h1R
  obtain ⟨-, c, E, φ, -, -, hE, hTch, -, -, -, -, -, hfT, hfh, hfU, hAch, hInv, hRA, hAX, -⟩ :=
    hTC K K' p κ red eB mt sB tB φB hW F₀ l X' hb.2 R hRX h1R'
  have hf0 : φ ≠ 0 := hfU.2.1
  have hFR : IsToricSum X' c E φ := by
    obtain ⟨d0, hfd⟩ := hfh
    exact ⟨d0, hTS K K' p F₀.toEquivariantBoundaryVariety l X' F₀.pe hb.2 c E hE hTch φ d0 hfT hfd⟩
  obtain ⟨r, a, χ, K₀, M, hr, hχ, hK, hgA, hJg, hJM⟩ :=
    hCJ K K' p κ red eB mt sB tB φB hW F₀ l X' hb.2 c E φ hE hTch hfT hfh hf0 hAch hInv hAX J hJ
  obtain ⟨-, hpi⟩ := mem_radicalIn_and_idealNorm_eq_of_away hB hPt hM hAX
  choose s hs using fun i => Ideal.Quotient.mk_surjective (c.fch.ι (a i))
  choose d T hd hTq using fun i => SupNormOnBall.exists_supNormOnBall_max_pow_eq_sup_untiltNorm V hAC c.C (s i) N hb.1 (K₀ + M)
  set D : ℕ := ∏ i, d i with hDdef
  have hdvd : ∀ i, d i ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hd i
  have hL : ∀ i, (K₀ + M) * d i < (K₀ + M) * D + 1 := fun i =>
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hD0 (hdvd i)))
  choose aT hap using (c.fch.modπ ((K₀ + M) * D + 1)).1
  set Tf : Finset K' := (Finset.univ.biUnion fun i => (T i).image fun t =>
    (χ i ^ d i * chartElement (K' := K') c (aT t)) ^ (D / d i)) ∪ {chartBoundaryGenerator (K' := K') c ^ ((K₀ + M) * D)} with hTf
  have hwA : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec (away (toricChart c.A (E : Set K')) φ)) :=
    ⟨⟨hw.1.1, hw.1.2.1, R, hRA, hcR⟩, hw.2⟩
  have perP : ∀ Q : UntiltPoint V k K' tB, Q.LiesOver w → 0 ≤ ClosedOpenMoves.supIdealNormOnMoves V N X' J Q false ∧
      (⨆ f ∈ Tf, w.v f) = ClosedOpenMoves.supIdealNormOnMoves V N X' J Q false ^ D := by
    intro Q hQw
    obtain ⟨j, τ, hl⟩ := exists_isChartLift_of_mem_boundaryTube hM hX hAC hCy hB hPt hAX hpi hQw hwA
    obtain ⟨h1, h2, h3⟩ := supOverMoves_pow_eq_max_of_homogeneous hLaurentConstOnBall hW hAC hCy hb hbig hBR hZL hM hB hPt hE hFR hfT hf0 hAch hAX hpi hJ.1 hr hs hχ hgA
      hJg hK hJM hdvd hL hap hTq hQw hwA hl
    obtain ⟨hge, -⟩ := pow_le_supOverMoves_and_exists_isMove hLaurentConstOnBall hW hAC hCy hb hbig hZL hM hB hPt hE hFR hfT hf0 hAch hAX hpi hJ.1 hJM hQw hwA hl
    have he0 := (pos_and_isUnitIn_logCoords_of_mem_tube hM hAX hpi hB hwA.1).1
    have b4 : 0 ≤ ClosedOpenMoves.supIdealNormOnMoves V N X' J Q false := (pow_nonneg he0.le M).trans hge
    refine ⟨b4, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.biSup_eq_of_le_of_exists_ge (fun f => w.v f) (pow_nonneg b4 D) (fun f hf => ?_) ?_⟩
    · rcases Finset.mem_union.1 hf with hf | hf
      · obtain ⟨i, -, hfi⟩ := Finset.mem_biUnion.1 hf
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hfi
        exact h1 i t ht
      · rw [Finset.mem_singleton.1 hf]
        exact h2
    · obtain ⟨i, t, ht, hle⟩ := h3
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        Finset.mem_image.2 ⟨t, ht, rfl⟩⟩), hle⟩
  obtain ⟨a0, ha⟩ := perP P hP
  obtain ⟨a0', ha'⟩ := perP P' hP'
  exact le_of_eq ((pow_left_inj₀ a0' a0 hD0.ne').1 (ha'.symm.trans ha))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.stableNormEqClosedMoveSup_of_monomialGeneratorsAway [IsLocalRing k] (hX : ChartPointExtendsAlongChartMap.{u}) (hRefl : GaussPoint.OpenMoveRefl k) (hTC : ExistsLocalizedToricChartOfBlowupOverBase k) (hTS : HomogeneousEqSumLaurentMonomials k) (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k)
    (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hCJ : AdmissibleIdealMonomialGeneratorsAway k) (hZL : ClosedMoveOfLiftInBall k) (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) : ClosedOpenMoves.StableNormEqClosedMoveSup k :=
  ClosedMoveSupremum.stableNormEqClosedMoveSup_of_closedMoveSupLeOfSameImage k hRefl (closedMoveSup_const_of_admissibleIdealMonomialGeneratorsAway k hX hTC hTS hLaurentConstOnBall hBR hCJ hZL hM hB hPt)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
