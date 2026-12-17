import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryPointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RestrictionToBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianConditionOfLogCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianNorm
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → Λ}

theorem exists_untiltPoint_mem_boundaryPoints_liesOver (hPt : ValuativePointProperties Λ) (hM : ModelProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hBig : TubeCoveredByUntiltPoints Vp t F) {W : PointSpace Λ K}
    (hW : IsSncInvariantOpen F W) {R' : Subalgebra Λ K} (hR'W : R' ∈ W) (hR'Z : (1 : K) ∉ frameBoundaryIdeal F R')
    (w : LocalSeminorm Λ K) (hwR : w.R = ⊤) (hc : w.IsCentredAt R') :
    ∃ P : UntiltPoint Vp Λ K t, P.LiesOver w ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F W ∧ IsCenter P R' := by
  obtain ⟨⟨W1, hW1m, hWW1⟩, -⟩ := hW
  have hvar := hM.var hW1m
  have hR'1 := hWW1.1 hR'W
  obtain ⟨⟨w₀, hw₀t, hw₀R, -⟩, -⟩ := hM.surj hW1m hR'1
  have hwt : w ∈ F.tube F.X := by
    rw [← hvar.2.2.2.2.1]
    refine ⟨?_, ?_, R', hR'1, hc⟩
    · rw [hwR, ← hw₀R]; exact hw₀t.1
    · rw [hwR, ← hw₀R]; exact hw₀t.2.1
  have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W1 F.X := hvar.2.2.1.1
  have e3 : idealNorm W1 (pullback F.X F.π) w = idealNorm F.X F.π w :=
    hPt.norm_pull F.var hvar.1 hOv F.idl ⟨R', hR'1, hc⟩
  have hIW : IsCoherentIdeal W1 (pullback F.X F.π) := hvar.2.2.2.1.1
  obtain ⟨-, -, -, -, -, hle1, hiff⟩ := hPt.norm_ops (W := W1) (I := pullback F.X F.π) (J := pullback F.X F.π) (w := w)
    hvar.1 hIW hIW ⟨R', hR'1, hc⟩
  have hz : idealNorm F.X F.π w < 1 := by
    rw [← e3]
    exact lt_of_le_of_ne hle1 fun h1 => hR'Z ((hiff R' hR'1 hc).1 h1)
  obtain ⟨P, hPo⟩ := hBig w ⟨hwt, hz⟩
  exact ⟨P, hPo, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryPointsOverBase.mem_boundaryPoints_of_liesOver F hPo hwt hz hR'W hc, RestrictionToBase.isCentredAt_of_liesOver hPo hc⟩

end
end JacobianNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
