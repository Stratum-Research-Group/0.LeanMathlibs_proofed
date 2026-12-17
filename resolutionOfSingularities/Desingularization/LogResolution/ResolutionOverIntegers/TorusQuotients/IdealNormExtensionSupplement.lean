import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.CenterOfDominatingRing
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MoveInvariantIdealCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTubeSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormExtensionSupplement
open scoped BigOperators
section
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.of_normalizedBlowupProperties_of_existsSeminormPointUnder (k : Type u) [CommRing k] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVr : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k)
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsSeminormPointUnder k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExistsMoveInvariantIdealOfStableOpen k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hAC hCy F₀ N? l X' hp hbase Y W₁ J hW₁ hYW hInv hEq hJ P R hP
    hR hc hst
  obtain ⟨J₁, hJ₁, rfl⟩ := hW₁
  have hW : X'.F.IsBlowupModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J₁) := ⟨J₁, hJ₁, rfl⟩
  have hWv : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J₁) := (hM.var hW).1
  obtain ⟨RY, hRY, -, -, -, -, -, -, hdY⟩ := id hR
  obtain ⟨hJc, heq⟩ := hM.closeUp K' l X'.F (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J₁) Y J hW hYW ⟨RY, hRY⟩ hInv hJ
  obtain ⟨J'', d, hJ'', e, hnorm⟩ := hM.blowupBlowup K' l X'.F J₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.extendByClosure Y J) hJ₁ hJc
  have hop : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup Y J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J'') := by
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
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩))
  have hjY : j ∈ RY := hdom.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.apply_subset_of_isCoherentIdeal X'.F.var hJ₁.1 hR0 hj)
  have hmono : j ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.boundaryMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X'.F.X X'.F.π) RY :=
    ⟨hjY, hj0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.pullback_boundaryIdeal_subset_radicalIn hVr hB X'.F hJ₁ hR0 hdom hRA hjY hI⟩
  have hcY : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P RY := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isCenterOf_of_dominates hc hdY
  have hPY : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F Y := ⟨hP.1, hP.2.1, ⟨RY, hRY, hcY⟩, hP.2.2.2⟩
  have key : ∀ X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K', X ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf X RY →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J'' X = X.seminorm j ^ d * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm Y J X := by
    intro X hX hXc
    obtain ⟨w, hw⟩ := hT K' p O V hCy X
    have hwt : w ∈ X'.F.tube X'.F.X := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.mem_boundaryTube_of_mem_untiltTube hw hX).1
    have hwc : w.IsCentredAt RY := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt hw).1 hXc
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.untiltIdealNorm_eq_idealNorm hw X'.F.X J'', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.untiltIdealNorm_eq_idealNorm hw Y J, hnorm w hwt,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.idealNorm_eq_toFun_of_forall_eq_mul hPt X'.F hJ₁.1 hR0 hdom hj hI hwc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.idealNorm_extendByClosure hPt hWv hYW.1 heq hRY hwc, hw.2]
  intro Q hQ
  obtain ⟨RQ, hRQ, hsg, hmq⟩ := hEq.2 P hPY Q hQ
  obtain ⟨w, hw⟩ := hT K' p O V hCy P
  have e1 : RQ = RY := hPt.cen_uniq hWv (hYW.1 hRQ) (hYW.1 hRY) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt hw).1 hsg.1)
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt hw).1 hcY)
  subst e1
  rw [key Q hQ.2.1 hsg.2.1, key P hP hcY, hmq j hmono, hst Q hQ]

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormExtensionSupplement
