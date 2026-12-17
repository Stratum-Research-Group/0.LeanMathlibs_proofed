import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscRadius
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase boundaryTube)
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.restrictionOfOpenMoveMemTube_of_tubePointsHaveSetup (k : Type u) [CommRing k] [IsLocalRing k] (hTubePointsHaveSetup : PolydiscEvaluation.TubePointsHaveSetup k) (hEv : PolydiscEvaluation.ExistsEvalAtPolydiscPoint k) (hPM : PolydiscEvaluation.PolydiscPointIsClosedMove k)
    (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hOZ : ComapBaseIsLocalizationOfChart k) : RestrictedUntiltPoint.RestrictionOfOpenMoveMemTube k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hFrobeniusLiftBase hac hCy F₀ N l X' XB hb _ _ P' Q' hmv hP
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hFrobeniusLiftBase
  obtain ⟨hP'X, hQ'X, hball', htilt⟩ := hmv
  have hball := RestrictedUntiltPoint.inBall_restrictUntiltPoint (K := K) hball'
  obtain ⟨S⟩ := hTubePointsHaveSetup K K p O V κ red eB mt sB tB φB hFrobeniusLiftBase hac hCy F₀ N 0 XB hb _ hP
  obtain ⟨S'⟩ := hTubePointsHaveSetup K K' p O V κ red eB mt sB tB φB hFrobeniusLiftBase hac hCy F₀ N l X' hb P' hP'X
  have hr : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P' ^ N) = V.v S.ρ := by
    rw [← untiltIdealNorm_restrictUntiltPoint_eq_of_chartAxioms hBase hCy hP'X hP, polydiscData_radius_eq_untiltIdealNorm_pow hBase hCy hP S]
  have hr1 : V.v S.ρ < 1 := polydiscData_radius_lt_one S hb.1
  rw [hr] at hball
  obtain ⟨ε, ψ, hε, hrad, hspan, hη⟩ := exists_isOpenUnitBallPoint_of_inBall hBR hac hCy _
    S.c S.j S.τ S.J S.isFormalExpansionMap S.lift hr1 hball
  let q : LaurentGaussNorm.PolydiscPoint p O S.c.n 0 := (ε, ψ, fun i => Fin.elim0 i)
  have hΦ : Ideal.span {q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)} = Ideal.span {(RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q').ξ} := by
    show Ideal.span {ψ (distinguishedPowerSeries (∏ i, S.τ i ^ S.c.C.α i) S.h)} = _
    rw [← S.phi]
    exact hspan
  have hΦm : q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {(RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q').ξ} := by
    rw [← hΦ]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨e, he⟩ := hEv K K p O V κ red eB mt sB tB φB hFrobeniusLiftBase hac hCy F₀ N 0 XB hb _ hP S q hε _
    (RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q').dist hΦm
  obtain ⟨Qt, hξ, -, hLau, -, -, -, hopen⟩ := hPM K K p O V κ red eB mt sB tB φB hFrobeniusLiftBase hac hCy F₀ N 0 XB hb
    _ hP S q ⟨hε, hrad.le⟩ _ (RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q').dist hΦ e he
  have hmvt := hopen hrad (fun i => i.elim0)
  have hag : ∀ a ∈ S.c.A, SameWittValueAt (RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q') Qt a := by
    intro a ha
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (S.c.fch.ι ⟨a, ha⟩)
    refine sameWittValueAt_of_eval_eq ?_ ?_ (ψ (S.J s)) (hη ⟨a, ha⟩ s hs) (hLau.2.1 ⟨a, ha⟩ s hs)
    · rw [IsScalarTower.coe_toAlgHom', Algebra.algebraMap_self, RingHom.id_apply]
    · unfold PolydiscEvaluation.toExtensionField; rw [Algebra.algebraMap_self, RingHom.id_apply]
  have hvU : ∀ i, IsUnitIn Q'.R (X'.v i) := by
    intro i
    obtain ⟨vb, c, h1, h2, hc⟩ := htilt i
    rw [if_pos rfl] at hc
    refine isUnitIn_of_isTiltAt hCy Q' h2 ?_
    rw [map_mul]
    refine mul_ne_zero ?_ ?_
    · intro h0
      apply S'.vne i
      rw [seminorm_eq_of_isTiltAt hCy P' h1, h0]
      rfl
    · intro h0
      rw [V.eq_zero c h0, zero_sub, Valuation.map_neg, map_one] at hc
      exact lt_irrefl _ hc
  have hL1 : IsLocalizationOf S.c.A (RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q').R :=
    hOZ K K' p κ red eB mt sB tB φB hFrobeniusLiftBase F₀.toEquivariantBoundaryVariety l X' Q'.R hQ'X.1 hQ'X.2.1 hvU S.c.A S.c.chart S.c.sub (fun a ha => by
      obtain ⟨-, h1, -⟩ := hag a ha
      exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.mem_comapBase.1 h1)
  have hL2 : IsLocalizationOf S.c.A Qt.R := by
    have := hOZ K K p κ red eB mt sB tB φB hFrobeniusLiftBase F₀.toEquivariantBoundaryVariety 0 XB Qt.R hmvt.2.1.1 hmvt.2.1.2.1 (fun i => i.elim0) S.c.A S.c.chart S.c.sub
      (fun a ha => by
        obtain ⟨-, -, h2, -⟩ := hag a ha
        rw [Algebra.algebraMap_self, RingHom.id_apply]; exact h2)
    rwa [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.comapBase_self] at this
  have hE := support_eq_and_seminorm_eq_of_sameWittValueAt hCy hξ.symm hL1 hL2 hag
  exact mem_untiltTube_congr hE.1.symm (fun f => (hE.2 f).symm) hmvt.2.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue
