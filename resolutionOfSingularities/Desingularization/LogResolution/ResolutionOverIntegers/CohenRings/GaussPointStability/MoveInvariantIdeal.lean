import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveInvariantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SncCenterOpenUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.existsMoveInvariantIdealOfStableOpen (k : Type u) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : VarietyProperties k) (hPt : ValuativePointProperties k) (hM : ModelProperties k)
    (hN : NormalizedBlowupProperties k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ExistsMoveInvariantIdealOfStableOpen k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hAC hCy F₀ N? l X' hbase Y W₁ J hW₁ hYW hInv hEq hJ P R hP
    hR hc hst
  obtain ⟨J₁, hJ₁, rfl⟩ := hW₁
  have hW : X'.F.IsBlowupModel (normalizedBlowup X'.F.X J₁) := ⟨J₁, hJ₁, rfl⟩
  have hWv : IsNormalVariety (normalizedBlowup X'.F.X J₁) := (hM.var hW).1
  obtain ⟨RY, hRY, -, -, -, -, -, -, hdY⟩ := id hR
  obtain ⟨hJc, heq⟩ := hM.closeUp K' l X'.F (normalizedBlowup X'.F.X J₁) Y J hW hYW ⟨RY, hRY⟩ hInv hJ
  obtain ⟨J'', d, hJ'', e, hnorm⟩ := hM.blowupBlowup K' l X'.F J₁ (extendByClosure Y J) hJ₁ hJc
  have hop : IsOpenSubspace (normalizedBlowup Y J) (normalizedBlowup X'.F.X J'') := by
    rw [e, hN.congr (fun R hR => (heq R hR).symm)]
    exact (hN.res hWv hJc.1 hYW).2
  refine ⟨J'', hJ'', hop.1 hR, ?_⟩
  obtain ⟨R0, hR0, j, hj, hj0, A, hA, hRA, hdom⟩ := hYW.1 hRY
  have hAY : A ≤ RY := by
    obtain ⟨q, -, e'⟩ := hRA
    intro x hx; rw [e']; exact Algebra.subset_adjoin (Or.inl hx)
  have hI : ∀ g ∈ J₁ R0, ∃ r ∈ RY, g = r * j := by
    intro g hg
    refine ⟨g / j, hAY ?_, (div_mul_cancel₀ g hj0).symm⟩
    rw [hA]
    exact NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩))
  have hjY : j ∈ RY := hdom.1 (TubeSupremum.apply_subset_of_isCoherentIdeal X'.F.var hJ₁.1 hR0 hj)
  have hmono : j ∈ boundaryMonoid (pullback X'.F.X X'.F.π) RY :=
    ⟨hjY, hj0, pullback_boundaryIdeal_subset_radicalIn hVr hB X'.F hJ₁ hR0 hdom hRA hjY hI⟩
  have hcY : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P RY := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.isCenter_of_dominates hc hdY
  have hPY : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F Y := ⟨hP.1, hP.2.1, ⟨RY, hRY, hcY⟩, hP.2.2.2⟩
  have key : ∀ X : UntiltPoint V k K' t, X ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F X'.F.X → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X RY →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X J'' X = X.seminorm j ^ d * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y J X := by
    intro X hX hXc
    obtain ⟨w, hw⟩ := hT mt t K' p O V hCy X
    have hwt : w ∈ X'.F.tube X'.F.X := (GaussPoint.mem_boundaryTube_of_mem_untiltTube hw hX).1
    have hwc : w.IsCentredAt RY := (GaussPoint.isCenter_iff_isCenteredAt hw).1 hXc
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hw X'.F.X J'', GaussPoint.untiltIdealNorm_eq_idealNorm hw Y J, hnorm w hwt,
      idealNorm_eq_toFun_of_forall_eq_mul hPt X'.F hJ₁.1 hR0 hdom hj hI hwc, idealNorm_extendByClosure hPt hWv hYW.1 heq hRY hwc, hw.2]
  intro Q hQ
  obtain ⟨RQ, hRQ, hsg, hmq⟩ := hEq.2 P hPY Q hQ
  obtain ⟨w, hw⟩ := hT mt t K' p O V hCy P
  have e1 : RQ = RY := hPt.cen_uniq hWv (hYW.1 hRQ) (hYW.1 hRY) ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hsg.1)
    ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hcY)
  subst e1
  rw [key Q hQ.2.1 hsg.2.1, key P hP hcY, hmq j hmono, hst Q hQ]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
