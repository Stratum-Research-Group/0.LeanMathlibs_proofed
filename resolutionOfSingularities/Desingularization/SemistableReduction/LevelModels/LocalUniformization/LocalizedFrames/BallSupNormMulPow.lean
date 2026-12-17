import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallRadiusAttainment
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A : LocalizedFrame vk}

theorem supNormOnBall_eq_of_dominates (C : LogTaylorCalculus vk) {s s' : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hs' : A.IsStableIdeal s') (hLR : IsLogRefinement A.F s s')
    {w : A.Point} (hw : w ∈ A.F.tube A.variety) {R y : Subalgebra vk.integer A.K} (hR : R ∈ normalizedBlowup A.variety s') (hwR : w.HasCenter R)
    (hy : y ∈ normalizedBlowup A.variety s) (hgy : HasLogCoordinates A.boundaryIdeal y) (hd : Dominates R y) :
    HasLogCoordinatesAtCenter A.F s w ∧ HasLogCoordinates A.boundaryIdeal R ∧ ∀ J, A.F.IsAdmissibleIdeal A.variety J → ∀ r, 0 ≤ r → r ≤ 1 → supNormOnBall A.F s' J r w = supNormOnBall A.F s J r w := by
  have hCy : IsCenterOnModel A.F s w y := ⟨hy, hasCenter_of_dominates hwR hd⟩
  have hCR : IsCenterOnModel A.F s' w R := ⟨hR, hwR⟩
  have hLogBlowupPoint := (hLR w hw y R hCy hCR).2 hgy
  obtain ⟨hgR, -, hJ⟩ := C.lb.good A.pp hs.1 hs'.1 hw hCy hCR hgy hLogBlowupPoint
  exact ⟨⟨y, hCy, hgy⟩, hgR, fun J hJ' r h0 h1 => (hJ J hJ').2 r h0 h1⟩

theorem supNormOnBall_idealMul_idealPow (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (FC : FamilyLemmas vk) {s W g₂ : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hW : A.IsStableIdeal W)
    (h2 : A.IsStableIdeal g₂) {w : A.Point} (hw : w ∈ A.F.tube A.variety) (hG : HasLogCoordinatesAtCenter A.F s w) (hse2 : A.BoundsIdealAt s g₂ w) (E ν : ℕ) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    supNormOnBall A.F s (idealMul W (idealMul (idealPow s E) (idealPow g₂ ν))) r w =
      supNormOnBall A.F s (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal W) r w * (A.idealNorm s w ^ E * A.idealNorm g₂ w ^ ν) := by
  obtain ⟨η, hη, -, hJ⟩ := exists_idealNorm_eq_supNormOnBall C hs hw hG h0 h1
  have hStableIdealPow := isStableIdeal_idealPow C hs E
  have hGν := isStableIdeal_idealPow C h2 ν
  have hH : A.IsStableIdeal (idealMul W (idealMul (idealPow s E) (idealPow g₂ ν))) := isStableIdeal_idealMul C hW (isStableIdeal_idealMul C hStableIdealPow hGν)
  rw [← (hJ _ hH.1).1, (idealNorm_idealMul_idealAdd_idealPow L hW (isStableIdeal_idealMul C hStableIdealPow hGν) hη).1, (idealNorm_idealMul_idealAdd_idealPow L hStableIdealPow hGν hη).1,
    (idealNorm_idealMul_idealAdd_idealPow L hs hs hη).2.2.1, (idealNorm_idealMul_idealAdd_idealPow L h2 h2 hη).2.2.1, (hJ W hW.1).1, (hJ s hs.1).1, (hJ g₂ h2.1).1,
    supNormOnBall_eq_idealNorm_of_boundsIdealAt C hs hs hw (boundsIdealAt_self C hs hw hG) h0 h1, supNormOnBall_eq_idealNorm_of_boundsIdealAt C hs h2 hw hse2 h0 h1, supNormOnBall_integralClosureIdeal L C FC hs hW hw hG h0 h1]

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius
