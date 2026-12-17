import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PositiveOrthantMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.MonomialsOfWeight
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousChartData
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials (positiveOrthant_fg mem_positiveOrthant_of_nsmul_mem closure_positiveOrthant_eq_top exists_nsmul_sub_mem_positiveOrthant prodMk_zero_eq_sum_zsmul_single zero_prodMk_eq_sum_nsmul_single)
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.Torification
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting)
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f)

theorem isSplitWithOrderUnit_torificChartMonoid (hr : 0 < r) (g : Fin r → ExponentLattice H.s H.cc) (hg : IsMonomialGeneratorFamily H g) :
    IsSplitWithOrderUnit (torificChartMonoid (positiveOrthant H.s) H.wt g) ((H.a₀, 0, 0) : ExponentLattice H.s H.cc) :=
  ((torificationLatticeSplitting H.s H.cc r (positiveOrthant H.s) H.a₀ H.wt H.q H.m₁ (positiveOrthant_fg _) (mem_positiveOrthant_of_nsmul_mem _) (closure_positiveOrthant_eq_top _)
    (fun i => le_trans zero_le_one (H.a₀_pos i)) (exists_nsmul_sub_mem_positiveOrthant H.a₀ H.a₀_pos) hr H.hq H.m₁_mem.1 H.m₁_mem.2.1
    H.m₁_mem.2.2).2.2 g hg).1

noncomputable def characterUnitsHom : Multiplicative (ExponentLattice H.s H.cc) →* K''ˣ where
  toFun a := Units.mk0 (H.χ (Multiplicative.toAdd a)) (H.χ_ne _)
  map_one' := by ext; simp [H.χ_zero]
  map_mul' a b := by ext; simp [H.χ_add]

theorem coe_characterUnitsHom (a : ExponentLattice H.s H.cc) : ((characterUnitsHom H (Multiplicative.ofAdd a) : K''ˣ) : K'') = H.χ a := rfl

theorem characterUnitsHom_zsmul (a : ExponentLattice H.s H.cc) (z : ℤ) :
    characterUnitsHom H (Multiplicative.ofAdd (z • a)) = characterUnitsHom H (Multiplicative.ofAdd a) ^ z := by
  rw [ofAdd_zsmul, map_zpow]

theorem character_nsmul (a : ExponentLattice H.s H.cc) (n : ℕ) : H.χ (n • a) = H.χ a ^ n := by
  rw [← coe_characterUnitsHom, ← coe_characterUnitsHom, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem character_sum {ι : Type} (s : Finset ι) (g : ι → ExponentLattice H.s H.cc) : H.χ (∑ i ∈ s, g i) = ∏ i ∈ s, H.χ (g i) := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.prod_empty, H.χ_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, H.χ_add, ih]

variable {r' f' : ℕ} (ψ : ExponentLattice H.s H.cc ≃+ (Fin r' → ℤ) × (Fin f' → ℤ))

noncomputable def chartUnit : Fin r' → K''ˣ := fun i => characterUnitsHom H (Multiplicative.ofAdd (ψ.symm (Pi.single i 1, 0)))

noncomputable def chartParameter : Fin f' → K'' := fun j => H.χ (ψ.symm (0, Pi.single j 1))

theorem unitMonomial_chartUnit (q : Fin r' → ℤ) : unitMonomial (chartUnit H ψ) q = H.χ (ψ.symm (q, 0)) := by
  unfold unitMonomial chartUnit
  rw [prodMk_zero_eq_sum_zsmul_single q, map_sum, ← coe_characterUnitsHom, ofAdd_sum, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, characterUnitsHom_zsmul]

theorem character_symm_zero_eq_prod_chartParameter_pow (n : Fin f' → ℤ) (hn : ∀ j, 0 ≤ n j) :
    H.χ (ψ.symm (0, n)) = ∏ j, chartParameter H ψ j ^ (n j).toNat := by
  rw [zero_prodMk_eq_sum_nsmul_single n hn, map_sum, character_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_nsmul, character_nsmul]
  rfl

theorem character_eq_mul_fst_snd (x : ExponentLattice H.s H.cc) :
    H.χ x = H.χ (ψ.symm ((ψ x).1, 0)) * H.χ (ψ.symm (0, (ψ x).2)) := by
  rw [← H.χ_add, ← map_add]
  simp

end
export Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials (single_mem_positiveOrthant eq_sum_toNat_smul_single_of_mem_positiveOrthant positiveOrthant_fg mem_positiveOrthant_of_nsmul_mem closure_positiveOrthant_eq_top exists_nsmul_sub_mem_positiveOrthant add_add_one_eq_add_of_addEquiv prodMk_zero_eq_sum_zsmul_single zero_prodMk_eq_sum_nsmul_single)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid
