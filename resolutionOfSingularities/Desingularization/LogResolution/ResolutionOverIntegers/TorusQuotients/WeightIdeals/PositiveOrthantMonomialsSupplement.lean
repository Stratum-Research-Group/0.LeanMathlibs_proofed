import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.ExtendedMonoidCharacters
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PositiveOrthantMonomials
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.SemistableReduction.SeriesFamilies.TorificationLattice
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PositiveOrthantMonomialsSupplement
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.isSplitWithOrderUnit_torificChartMonoid (hr : 0 < r) (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightGenerators H g) :
    _root_.Desingularization.SemistableReduction.BallFamilies.IsSplitWithOrderUnit (_root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g) ((H.a₀, 0, 0) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) :=
  ((_root_.Desingularization.SemistableReduction.BallFamilies.torificationLatticeSplits H.s H.cc r (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.a₀ H.wt H.q H.m₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.positiveOrthant_fg _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.mem_positiveOrthant_of_nsmul_mem _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.closure_positiveOrthant_eq_top _)
    (fun i => le_trans zero_le_one (H.a₀_pos i)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.exists_nsmul_sub_mem_positiveOrthant H.a₀ H.a₀_pos) hr H.hq H.m₁_mem.1 H.m₁_mem.2.1
    H.m₁_mem.2.2).2.2 g hg).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_nsmul (a : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) (n : ℕ) : H.χ (n • a) = H.χ a ^ n := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.coe_monomialUnitsHom_ofAdd, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.coe_monomialUnitsHom_ofAdd, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_sum {ι : Type} (s : Finset ι) (g : ι → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) : H.χ (∑ i ∈ s, g i) = ∏ i ∈ s, H.χ (g i) := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.prod_empty, H.χ_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, H.χ_add, ih]

variable {r' f' : ℕ} (ψ : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc ≃+ (Fin r' → ℤ) × (Fin f' → ℤ))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomialParameter : Fin f' → K'' := fun j => H.χ (ψ.symm (0, Pi.single j 1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_symm_zero_eq_prod_monomialParameter (n : Fin f' → ℤ) (hn : ∀ j, 0 ≤ n j) :
    H.χ (ψ.symm (0, n)) = ∏ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomialParameter H ψ j ^ (n j).toNat := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.zero_prodMk_eq_sum_nsmul_single n hn, map_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_nsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_nsmul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.monomial_eq_mul_monomial_fst_snd (x : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) :
    H.χ x = H.χ (ψ.symm ((ψ x).1, 0)) * H.χ (ψ.symm (0, (ψ x).2)) := by
  rw [← H.χ_add, ← map_add]
  simp

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PositiveOrthantMonomialsSupplement
