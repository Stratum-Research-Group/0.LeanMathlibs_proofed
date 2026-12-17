import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.MoveConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.NormsOfCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.MovesWithCentre
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.ball_move_of_point_move_and_same_centre (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.BallPointMoves.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.BallPointKeepsCentre.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.BallPointMovesWithCentre.{u} p := by
  intro sB Bs s X ρ hO hMC hE D O _ _ _ Vp hAC hF1 j₁ τ₁ hL hD τB ρ₀ ιB h hLB hπB hρ hFF hcc ht ε ψ hψ
  obtain ⟨jQ, hQ, hOM, hsp, hrd⟩ :=
    hM sB Bs s X ρ hO hMC hE D O Vp hAC hF1 j₁ τ₁ hL hD τB ρ₀ ιB h hLB hπB hρ hFF hcc ht ε ψ hψ
  exact ⟨jQ, hQ, hOM, hC sB Bs s X ρ hO hMC hE D O Vp hAC hF1 j₁ τ₁ hL hD τB ρ₀ ιB h hLB hπB hρ hFF hcc ht ε ψ hψ
    jQ hQ hOM hsp hrd, hsp, hrd⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.MovesWithCentre
