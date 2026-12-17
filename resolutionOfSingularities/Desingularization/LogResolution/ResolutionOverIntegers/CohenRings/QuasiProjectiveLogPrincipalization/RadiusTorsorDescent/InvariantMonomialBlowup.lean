import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.EqualizingLogBlowupConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupIsVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHull
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BlowupModelLiesOver end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BlowupModelLiesOver

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace InvariantMonomialBlowup
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.InvariantMonomialBlowup.normalizedBlowup_isOpenSubspace_of_isInvariantMonomialIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    (hPO : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.BlowupOfInvariantOpenIsOpenInModel k) [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {A : PointSpace k K}
    {mm : IdealSheaf k K} (hQ : F.IsAdmissibleIdeal F.X I) (hAo : IsOpenSubspace A (normalizedBlowup F.X I)) (hne : A.Nonempty)
    (hAinv : F.G.IsCoveredByHomogeneousCharts A) (hmm : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsInvariantMonomialIdeal F A mm) :
    (∃ W, F.IsBlowupModel W ∧ IsOpenSubspace (normalizedBlowup A mm) W) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup A mm) ∧
      ∀ w ∈ F.normSphere, w ∈ F.tube A → ∃ R ∈ normalizedBlowup A mm, w.IsCentredAt R := by
  have hcos : IsCosupportedIn A mm (pullback F.X F.π) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.isCosupportedIn_of_isInvariantMonomialIdeal hmm hAo.2
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hQ, rfl⟩
  obtain ⟨I', hQ', hop⟩ := hPO K j F I A mm hQ hAo hne hAinv ⟨hmm.1, hmm.2.1, hcos⟩
  have hWv : IsNormalVariety (normalizedBlowup F.X I) := (hM.var hW).1
  have hAv : IsNormalVariety A := hV.openVar K A _ hWv hAo hne
  refine ⟨⟨normalizedBlowup F.X I', ⟨I', hQ', rfl⟩, hop⟩, (hN.var hAv hmm.1).2.2.2 F.G hAinv hmm.2.1, ?_⟩
  intro w _ hwT
  obtain ⟨-, -, -, -, -, hiff⟩ := hM.var hW
  have hwRW := (hiff w.R).2 ⟨hwT.1, hwT.2.1⟩
  obtain ⟨R, hRA, cR⟩ := hwT.2.2
  obtain ⟨A', -, hRA', hA'A⟩ := hAo.2 R hRA
  have hle : A' ≤ R := by
    obtain ⟨q, -, rfl⟩ := hRA'
    intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  have hwRA : w.R ∈ A :=
    hA'A (hV.chart_mem hWv (hA'A.trans hAo.1) hwRW.1 (hle.trans cR.1))
  have h1 : (1 : K) ∈ mm w.R := by
    obtain ⟨-, n, hn⟩ := hcos w.R hwRA hwRW.2
    rw [one_pow, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.spanIn_eq_of_isCoherentIdeal hAv hmm.1 hwRA] at hn; exact hn
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus.exists_mem_normalizedBlowup_isCenteredAt hB hV hN hP hAv hmm.1 w hRA cR hwRA h1

end

end InvariantMonomialBlowup

namespace InvariantMonomialBlowup

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BlowupModelLiesOver

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eb : ℕ} {sb : Fin eb → k} {φb : k →+* k}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.InvariantMonomialBlowup.isCentredAt_of_liesOver {P : UntiltPoint V k K tt} {w : LocalSeminorm k K} (hO : P.LiesOver w) {R : Subalgebra k K} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) :
    w.IsCentredAt R := by
  refine ⟨by rw [hO.1]; exact h.1, fun f hf => ?_⟩
  rw [hO.2 f]; exact h.2 f hf

end

end InvariantMonomialBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves
