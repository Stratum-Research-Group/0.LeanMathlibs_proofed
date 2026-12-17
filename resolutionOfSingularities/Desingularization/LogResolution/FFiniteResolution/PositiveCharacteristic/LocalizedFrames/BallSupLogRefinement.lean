import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.BallSupAtRadius
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A : LocalizedFrame k}

theorem ballSup_eq_of_isLogRefinement (C : OrderCalculus k) {s s' : IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') (hLR : IsLogRefinement A.F s s')
    {w : A.Point} (hw : w ∈ A.F.tube A.space) {R y : Subalgebra k A.K} (hR : R ∈ normalizedBlowup A.space s') (hwR : w.HasCenterOn R)
    (hy : y ∈ normalizedBlowup A.space s) (hgy : IsLogRegular A.boundaryIdeal y) (hd : Dominates R y) :
    IsLogRegularAtCenter A.F s w ∧ IsLogRegular A.boundaryIdeal R ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w := by
  have hCy : IsCenterOnBlowup A.F s w y := ⟨hy, hasCenter_of_dominates hwR hd⟩
  have hCR : IsCenterOnBlowup A.F s' w R := ⟨hR, hwR⟩
  have hLogBlowupPoint := (hLR w hw y R hCy hCR).2 hgy
  obtain ⟨hgR, -, hJ⟩ := C.lb.good A.pp hs.1 hs'.1 hw hCy hCR hgy hLogBlowupPoint
  refine ⟨⟨y, hCy, hgy⟩, hgR, ?_⟩
  intro J hJ' r h0 h1
  exact (hJ J hJ').2 r h0 h1

theorem ballSup_mulIdeal_powIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (FC : FamilyHypotheses k) {s W g₂ : IdealSheaf k A.K} (hs : A.IsStable s) (hW : A.IsStable W)
    (h2 : A.IsStable g₂) {w : A.Point} (hw : w ∈ A.F.tube A.space) (hG : IsLogRegularAtCenter A.F s w) (hse2 : A.IsDominatedAt s g₂ w) (E ν : ℕ) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ballSup A.F s (mulIdeal W (mulIdeal (powIdeal s E) (powIdeal g₂ ν))) r w =
      ballSup A.F s (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W) r w * (A.idealNorm s w ^ E * A.idealNorm g₂ w ^ ν) := by
  obtain ⟨η, hη, -, hJ⟩ := exists_point_idealNorm_eq_ballSup C hs hw hG h0 h1
  have hStablePow := isStable_powIdeal C hs E
  have hGν := isStable_powIdeal C h2 ν
  have hH : A.IsStable (mulIdeal W (mulIdeal (powIdeal s E) (powIdeal g₂ ν))) := isStable_mulIdeal C hW (isStable_mulIdeal C hStablePow hGν)
  rw [← (hJ _ hH.1).1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L hW (isStable_mulIdeal C hStablePow hGν) hη).1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L hStablePow hGν hη).1,
    (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L hs hs hη).2.2.1, (idealNorm_mulIdeal_addIdeal_powIdeal_integralClosureIdeal L h2 h2 hη).2.2.1, (hJ W hW.1).1, (hJ s hs.1).1, (hJ g₂ h2.1).1,
    ballSup_eq_idealNorm_of_isDominatedAt C hs hs hw (isDominatedAt_self C hs hw hG) h0 h1, ballSup_eq_idealNorm_of_isDominatedAt C hs h2 hw hse2 h0 h1,
    ballSup_integralClosureIdeal L C FC hs hW hw hG h0 h1]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
