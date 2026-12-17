import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivarianceOfStableIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBoundSupplement
open scoped BigOperators
section
universe u

section
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_nonneg (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K) (x : K) : 0 ≤ P.seminorm x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_mul (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (P.R.mul_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, map_mul, (hCy P.ξ P.dist).2.2.1]
  push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_add_le_max (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (P.R.add_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x + y, P.R.add_mem hx hy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [this, map_add]
  have h := (hCy P.ξ P.dist).2.2.2.1 (P.η ⟨x, hx⟩) (P.η ⟨y, hy⟩)
  have h' : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩ + P.η ⟨y, hy⟩) : NNReal) : ℝ) ≤
      ((max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨y, hy⟩)) : NNReal) : ℝ) := by
    exact_mod_cast h
  simpa using h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_one (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K) : P.seminorm 1 = 1 := by
  have h1 : P.seminorm 1 = P.seminorm 1 * P.seminorm 1 := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.seminorm_mul hCy P P.R.one_mem P.R.one_mem, one_mul]
  have h0 : P.seminorm 1 ≠ 0 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
    rw [dif_pos P.R.one_mem]
    have : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
    rw [this, map_one]
    intro h
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ 1 = 0 := by exact_mod_cast h
    have : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) := (hCy P.ξ P.dist).2.1
    exact one_ne_zero (((hCy P.ξ P.dist).2.2.2.2.1 1).1 h2)
  have := mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm).symm
  linarith [this]

end
end

section
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

end
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBoundSupplement
