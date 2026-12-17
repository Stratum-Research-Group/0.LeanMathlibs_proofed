import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMovesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivarianceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivarianceOfStableIdeals
open scoped BigOperators
section
universe u

section
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.untiltIdealNorm_nonneg (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K') (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K') (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm W J P := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm
  apply Real.sSup_nonneg
  rintro t ⟨R, -, -, f, -, rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm; split_ifs <;> simp
end
end

section
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.equivariantOfStableIdealOverEquivariant_of_openMoveFixesCenterAndMonomials (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveFixesCenterAndMonomials k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivariantOfStableIdealOverEquivariant k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hAC hCy F₀ N? l X' hpp hBo W₁ U₁ U J hW₁ hU₁ hInv₁ hEq hJ hU _ _
    hGood hSt
  refine ⟨hGood, fun P hP Q hQ => ?_⟩
  have hP' := hP
  obtain ⟨-, -, ⟨R, hR, hc⟩, -⟩ := hP'
  obtain ⟨h1, h2⟩ := hA hloc K K' p O V hAC hCy F₀ N? l X' hpp hBo U₁ J (Or.inr ⟨W₁, hW₁, hU₁, hInv₁, hEq⟩) hJ P R
    hQ.1 (hU.1 hR) hc (fun Q' hQ' => hSt.2.2.2 P hP Q' hQ') Q hQ
  exact ⟨R, hR, h1, h2⟩
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivarianceOfStableIdeals
