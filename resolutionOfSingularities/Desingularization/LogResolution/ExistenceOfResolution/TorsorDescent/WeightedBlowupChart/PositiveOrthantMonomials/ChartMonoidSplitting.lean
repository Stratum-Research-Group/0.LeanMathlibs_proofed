import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.NormalityAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.ChartMonoidSplitting
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f)
variable {r' f' : ℕ} (ψ : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc ≃+ (Fin r' → ℤ) × (Fin f' → ℤ)) (Q'' : AddSubmonoid (Fin r' → ℤ))
  (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.ChartMonoidSplits : Prop := ∀ x, x ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_mem_blowupChart {x : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc} (hx : x ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g) : H.χ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g :=
  Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.symm_fst_mem_torificChartMonoid (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.ChartMonoidSplits H ψ Q'' g) {q : Fin r' → ℤ} (hq : q ∈ Q'') : ψ.symm (q, 0) ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g := by
  rw [hmem]; simp [hq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.symm_single_mem_torificChartMonoid (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.ChartMonoidSplits H ψ Q'' g) (j : Fin f') : ψ.symm (0, Pi.single j 1) ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g := by
  rw [hmem]; simp only [AddEquiv.apply_symm_apply]
  refine ⟨Q''.zero_mem, fun i => ?_⟩
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.ChartMonoidSplitting
