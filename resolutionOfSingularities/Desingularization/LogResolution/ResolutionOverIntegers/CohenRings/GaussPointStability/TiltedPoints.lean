import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SameWittValue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallOfOpenBall
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase boundaryTube)
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.mem_untiltTube_congr {Q1 Q2 : UntiltPoint V k K' tB} (hR : Q1.R = Q2.R) (hv : ∀ f, Q1.seminorm f = Q2.seminorm f) {j : ℕ}
    {F : EquivariantBoundaryVariety k K' j} {A : PointSpace k K'} (h : Q1 ∈ untiltTube (V := V) (t := tB) F A) : Q2 ∈ untiltTube (V := V) (t := tB) F A := by
  have hv' : Q1.seminorm = Q2.seminorm := funext hv
  have hc : ∀ R, IsCenter Q1 R ↔ IsCenter Q2 R := by
    intro R; unfold IsCenter; rw [hR, hv']
  have hu : ∀ W J, untiltIdealNorm W J Q1 = untiltIdealNorm W J Q2 := by
    intro W J; unfold untiltIdealNorm; simp only [hc, hv']
  obtain ⟨h1, h2, ⟨R, hR', hcR⟩, h3⟩ := h
  exact ⟨hR ▸ h1, hR ▸ h2, ⟨R, hR', (hc R).1 hcR⟩, (hu _ _) ▸ h3⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.isUnitIn_of_isTiltAt (hCy : UntiltFieldIsValued V) (Q : UntiltPoint V k K' tB) {x : K'} {c : O} (h : IsTiltAt Q x c)
    (hc : V.v c ≠ 0) : IsUnitIn Q.R x := by
  obtain ⟨hx, he⟩ := h
  refine isUnitIn_of_seminorm_ne_zero hCy Q hx ?_
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hCy Q.ξ Q.dist
  unfold UntiltPoint.seminorm
  rw [dif_pos hx, he, h6, h1, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V Q.ξ Q.dist).1 c]
  exact_mod_cast hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.seminorm_eq_of_isTiltAt (hCy : UntiltFieldIsValued V) (Q : UntiltPoint V k K' tB) {x : K'} {c : O} (h : IsTiltAt Q x c) : Q.seminorm x = V.v c := by
  obtain ⟨hx, he⟩ := h
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hCy Q.ξ Q.dist
  unfold UntiltPoint.seminorm
  rw [dif_pos hx, he, h6, h1, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V Q.ξ Q.dist).1 c]
end

section
variable {k K K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K''] [Algebra k K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue.exists_isOpenUnitBallPoint_of_inBall (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hac : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0}
    (ι : K →ₐ[k] K'') (c : ZariskiChart p F₀.π F₀.X) (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) (gg : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J) {P Q : UntiltPoint V k K'' tB}
    (hl : IsChartLift c ι P j τ) {r : NNReal} (hr : r < 1)
    (hball : InBall (π := F₀.π) (U := F₀.X) ι P Q r true) :
    ∃ (ε : Fin c.n → O) (ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε ψ ∧ ballRadius V ε < r ∧ Ideal.span {ψ (J (c.C.definingEquation p))} = Ideal.span {Q.ξ} ∧
      ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → ∃ h : ι (a : K) ∈ Q.R,
        Q.η ⟨_, h⟩ = algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ (J s))) := by
  have hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace F₀.X := F₀.var.2
  obtain ⟨j', τ', hj', hsc, hd⟩ := hB K K'' p O V hac hCy F₀.π F₀.X hsep ι c P Q j τ r true hl
    hr.le (fun h => absurd h (by decide)) hball
  rw [if_pos rfl] at hd
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < 1 := hd.trans hr
  obtain ⟨ε, ψ, hε, hspan, hdiff⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointSurjective V c.n c.S hac c.C j j' τ τ' J hl.2.1 hj'.2.1 gg hsc hd1
  obtain ⟨hlψ, hdψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.ballPointIsLiftWithDistEqRadius V c.n c.S c.C j τ J ε ψ hl.2.1 gg hε
  have hind := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIndependentOfLift V c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S) hac c.C j j j' (ψ.toRingHom.comp J) τ τ τ' τ
    hl.2.1 hl.2.1 hj'.2.1 hlψ (fun s => by simp) (fun s => by
      have h := neg_mem (hdiff s)
      rw [neg_sub] at h
      exact h) hsc hd1
  have hjQ := UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hj'
  refine ⟨ε, ψ, hε, ?_, ?_, fun a s hs => ?_⟩
  · rw [← hdψ, hind]
    exact hd
  · rw [hspan, hjQ]
  · obtain ⟨h, hη⟩ := hj'.2.2 a s hs
    refine ⟨h, Eq.trans hη.symm ?_⟩
    congr 1
    apply Ideal.Quotient.eq.mpr
    rw [← hjQ]
    exact hdiff s
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SameWittValue
