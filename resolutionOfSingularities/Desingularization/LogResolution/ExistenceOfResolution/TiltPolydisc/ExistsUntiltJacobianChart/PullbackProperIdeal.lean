import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.PullbackProperIdeal
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.one_not_mem_pullback (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
    (hIΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ) (hPΛ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (Tb : Finset Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb)
    (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsMatchedCenterSetting V F Fb red D T Tb P τP R Rb) :
    (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R := by
  obtain ⟨-, -, -, -, hDX, -, -, -, -, hπR, -, -, ⟨j, τ, hj, -, -⟩, ⟨hRn, w, hPw, hwc⟩, -⟩ := h
  obtain ⟨R₀, hR₀, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
  have c₀ : w.IsCentredAt R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwc hd
  obtain ⟨hv, -, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift_uniformizer V D P j hj
  have hwπ : w.v ((D.πR : D.R) : K) = P.seminorm ((D.πR : D.R) : K) := hPw.2 _
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.one_not_mem_pullback_of_toFun_le hPΛ F.var F.π hwc (hDX hR₀) c₀ (t := w.v ((D.πR : D.R) : K)) (w.nonneg _)
    (by rw [hwπ, hv]; exact hlt) (fun f hf => ?_)
  rw [← hIΛ.pull_self F.var F.idl (hDX hR₀), hπR R₀ hR₀] at hf
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toFun_le_of_mem_span c₀ (Set.singleton_subset_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ (D.πR).2))
    (w.nonneg _) (fun g hg => by rw [Set.mem_singleton_iff.1 hg]) f hf
  exact ⟨hd.1 key.1, key.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChart.PullbackProperIdeal
