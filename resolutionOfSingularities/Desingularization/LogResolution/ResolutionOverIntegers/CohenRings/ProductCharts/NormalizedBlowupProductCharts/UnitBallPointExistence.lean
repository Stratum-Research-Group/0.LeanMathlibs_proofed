import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UnitBallHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe u

namespace UnitBallPointExistence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]

theorem isCentredAt_of_liesOver {τ : TiltPoint Vp kb Kb} {w w0 : LocalSeminorm kb Kb} (hw : τ.LiesOver w) (hw0 : τ.LiesOver w0)
    {R : Subalgebra kb Kb} (hc : w.IsCentredAt R) : w0.IsCentredAt R := by
  obtain ⟨hR, hv⟩ := hw
  obtain ⟨hR0, hv0⟩ := hw0
  refine ⟨?_, fun f hf => ?_⟩
  · rw [hR0, ← hR]
    exact hc.1
  · rw [hv0 f, ← hv f]
    exact hc.2 f hf

theorem exists_isUnitBallPoint_of_tubeUnit (π : IdealSheaf kb Kb) (W : PointSpace kb Kb) (τ : TiltPoint Vp kb Kb) (Rb : Subalgebra kb Kb)
    (hW : IsNormalVariety W) (hc : IsCenterOfTiltPointIn W τ Rb) (τ' : TiltPoint Vp kb Kb) (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.InTiltUnitBall (V := Vp) π W τ τ') :
    ∃ h : Rb ≤ τ'.R, IsCenterOfTiltPointIn W τ' Rb ∧ IsUnitBallPoint Vp π Rb τ (τ'.η.comp (Subalgebra.inclusion h).toRingHom) := by
  obtain ⟨R, hRW, ⟨w, hw, hwc⟩, ⟨w', hw', hw'c⟩, ⟨ϖ, hϖ, hb, hclose⟩, hmono⟩ := hU
  obtain ⟨hRbW, w0, hw0, hw0c⟩ := hc
  have hRRb : R = Rb :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.eq_of_isCentredAt hW hRW hRbW hwc (isCentredAt_of_liesOver hw0 hw hw0c)
  subst hRRb
  have h : R ≤ τ'.R := fun x hx => by
    rw [← hw'.1]
    exact hw'c.1 hx
  have hR : R ≤ τ.R := fun x hx => by
    rw [← hw.1]
    exact hwc.1 hx
  refine ⟨h, ⟨hRW, w', hw', hw'c⟩, hR, ϖ, hϖ, fun f hf => (hb f hf).1, ?_, ?_, ?_⟩
  · intro f hf
    have := (hb f hf).2
    unfold TiltPoint.seminorm at this
    rwa [dif_pos (h f.2)] at this
  · intro f
    exact hclose f.1 (hR f.2) (h f.2) f.2
  · intro f hf
    exact hmono f.1 hf (hR f.2) (h f.2)

end UnitBallPointExistence

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
