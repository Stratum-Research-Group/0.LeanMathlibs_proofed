import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RestrictedMoveInTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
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

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.restrictUntiltPoint_eval (P' : UntiltPoint V k K' tB) {x : K} (h : x ∈ (RestrictedUntiltPoint.restrictUntiltPoint (K := K) P').R) :
    (RestrictedUntiltPoint.restrictUntiltPoint (K := K) P').η ⟨x, h⟩ = P'.η ⟨algebraMap K K' x, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.mem_comapBase.1 h⟩ := rfl
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.openMoveLiftsAlongRestriction_of_tubePointsHaveSetup (k : Type u) [CommRing k] [IsLocalRing k] (hTubePointsHaveSetup : PolydiscEvaluation.TubePointsHaveSetup k) (hEv : PolydiscEvaluation.ExistsEvalAtPolydiscPoint k) (hPM : PolydiscEvaluation.PolydiscPointIsClosedMove k)
    (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hOZ : ComapBaseIsLocalizationOfChart k) : RestrictedUntiltPoint.OpenMoveLiftsAlongRestriction k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hWB hac hCy F₀ N l X' XB hb _ _ P' Q hP'X hmv
  have hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hWB
  obtain ⟨hP, hQ, hball, -⟩ := hmv
  obtain ⟨S⟩ := hTubePointsHaveSetup K K' p O V κ red eB mt sB tB φB hWB hac hCy F₀ N l X' hb P' hP'X
  have hr : Real.toNNReal (untiltIdealNorm XB.F.X XB.F.π (RestrictedUntiltPoint.restrictUntiltPoint (K := K) P') ^ N) = V.v S.ρ := by
    rw [untiltIdealNorm_restrictUntiltPoint_eq_of_chartAxioms hBase hCy hP'X hP, polydiscData_radius_eq_untiltIdealNorm_pow hBase hCy hP'X S]
  have hr1 : V.v S.ρ < 1 := polydiscData_radius_lt_one S hb.1
  change InBall (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom k K K) (RestrictedUntiltPoint.restrictUntiltPoint (K := K) P') Q
    (Real.toNNReal (untiltIdealNorm XB.F.X XB.F.π (RestrictedUntiltPoint.restrictUntiltPoint (K := K) P') ^ N)) true at hball
  rw [hr] at hball
  obtain ⟨ε, ψ, hε, hrad, hspan, hη⟩ := exists_isOpenUnitBallPoint_of_inBall hBR hac hCy _
    S.c S.j S.τ S.J S.isFormalExpansionMap (RestrictedUntiltPoint.isChartLift_restrictUntiltPoint S.c S.lift) hr1 hball
  let q : LaurentGaussNorm.PolydiscPoint p O S.c.n l := (ε, ψ, fun _ => 1)
  have hΦ : Ideal.span {q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)} = Ideal.span {Q.ξ} := by
    show Ideal.span {ψ (distinguishedPowerSeries (∏ i, S.τ i ^ S.c.C.α i) S.h)} = _
    rw [← S.phi]
    exact hspan
  have hΦm : q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {Q.ξ} := by
    rw [← hΦ]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨e, he⟩ := hEv K K' p O V κ red eB mt sB tB φB hWB hac hCy F₀ N l X' hb P' hP'X S q hε _ Q.dist hΦm
  obtain ⟨Q', hξ, -, hLau, -, -, -, hopen⟩ := hPM K K' p O V κ red eB mt sB tB φB hWB hac hCy F₀ N l X' hb
    P' hP'X S q ⟨hε, hrad.le⟩ _ Q.dist hΦ e he
  have hmv' : IsMove (some N) X' P' Q' true := hopen hrad (fun i => by
    show V.v (((1 : Oˣ) : O) - 1) < 1
    rw [Units.val_one, sub_self, map_zero]
    exact zero_lt_one)
  have hag : ∀ a ∈ S.c.A, SameWittValueAt (RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q') Q a := by
    intro a ha
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (S.c.fch.ι ⟨a, ha⟩)
    obtain ⟨h2, e2⟩ := hLau.2.1 ⟨a, ha⟩ s hs
    refine sameWittValueAt_of_eval_eq (x := a) rfl ?_ (ψ (S.J s)) ⟨Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.mem_comapBase.2 h2, ?_⟩ (hη ⟨a, ha⟩ s hs)
    · rw [IsScalarTower.coe_toAlgHom', Algebra.algebraMap_self, RingHom.id_apply]
    · exact e2
  have hvU : ∀ i, IsUnitIn Q'.R (X'.v i) := by
    intro i
    refine isUnitIn_of_isTiltAt hCy Q' (hLau.2.2 i) ?_
    show V.v (S.vb i * ((1 : Oˣ) : O)) ≠ 0
    rw [Units.val_one, mul_one]
    intro h0
    apply S.vne i
    rw [seminorm_eq_of_isTiltAt hCy P' (S.tilt i), h0]
    rfl
  have hL1 : IsLocalizationOf S.c.A (RestrictedUntiltPoint.restrictUntiltPoint (K := K) Q').R :=
    hOZ K K' p κ red eB mt sB tB φB hWB F₀.toEquivariantBoundaryVariety l X' Q'.R hmv'.2.1.1 hmv'.2.1.2.1 hvU S.c.A S.c.chart S.c.sub (fun a ha => by
      obtain ⟨-, h1, -⟩ := hag a ha
      exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.mem_comapBase.1 h1)
  have hL2 : IsLocalizationOf S.c.A Q.R := by
    have := hOZ K K p κ red eB mt sB tB φB hWB F₀.toEquivariantBoundaryVariety 0 XB Q.R hQ.1 hQ.2.1 (fun i => Fin.elim0 i) S.c.A S.c.chart S.c.sub
      (fun a ha => by
        obtain ⟨-, -, h2, -⟩ := hag a ha
        rw [Algebra.algebraMap_self, RingHom.id_apply]; exact h2)
    rwa [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.comapBase_self] at this
  have hE := support_eq_and_seminorm_eq_of_sameWittValueAt hCy hξ hL1 hL2 hag
  exact ⟨Q', hmv', fun f => by rw [← RestrictedUntiltPoint.restrictUntiltPoint_seminorm]; exact hE.2 f⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue
