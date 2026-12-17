import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallQuotient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdjoinedComapUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

abbrev adjoinComapUnit (i : K →ₐ[k] K') (R' : Subalgebra vk.integer K') (v : K') : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set K) ∪ {v, v⁻¹})

theorem zpow_mem_of_mem_of_inv_mem {S : Subalgebra vk.integer K'} {v : K'} (h1 : v ∈ S) (h2 : v⁻¹ ∈ S) (n : ℤ) : v ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact S.pow_mem h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact S.pow_mem h2 m

theorem pow_mul_zpow_neg_eq_mul_pow (y c μ : K') (M : ℕ) (e : ℤ) (hμ : μ ≠ 0) :
    y ^ M * c ^ (-e) = (μ ^ M * c) ^ (-e) * (y * μ ^ e) ^ M := by
  rw [mul_zpow, mul_pow, ← zpow_natCast (μ ^ e), ← zpow_mul, ← zpow_natCast μ M, ← zpow_mul]
  have hone : μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ)) = 1 := by
    rw [← zpow_add₀ hμ]
    ring_nf
    simp
  calc y ^ M * c ^ (-e)
      = (μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ))) * (c ^ (-e) * y ^ M) := by
        rw [hone]; ring
    _ = _ := by ring

theorem isIntegral_adjoinComapUnit_of_hasWeight (i : K →ₐ[k] K') (μ : K') (M : ℕ) (hM : 0 < M) (c : K) (R' : Subalgebra vk.integer K')
    (v : K') (hv : v = μ ^ M * i c) (hu : IsUnitIn R' v) (h : K') (hh : h ∈ R') (e : ℤ) (hw : HasWeight i μ e h) :
    IsIntegral (adjoinComapUnit i R' v) h := by
  obtain ⟨y, rfl⟩ := hw
  have hv0 : v ≠ 0 := hu.2.1
  have hμ : μ ≠ 0 := by
    rintro rfl
    apply hv0
    rw [hv, zero_pow hM.ne', zero_mul]
  have hid : i (y ^ M * c ^ (-e)) = v ^ (-e) * (i y * μ ^ e) ^ M := by
    rw [map_mul, map_pow, map_zpow₀, hv]
    exact pow_mul_zpow_neg_eq_mul_pow (i y) (i c) μ M e hμ
  have hz : y ^ M * c ^ (-e) ∈ R'.comap (i.restrictScalars vk.integer) := by
    rw [Subalgebra.mem_comap, AlgHom.coe_restrictScalars', hid]
    exact R'.mul_mem (zpow_mem_of_mem_of_inv_mem hu.1 hu.2.2 _) (R'.pow_mem hh M)
  have h1 : v ∈ adjoinComapUnit i R' v := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have h2 : v⁻¹ ∈ adjoinComapUnit i R' v := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have h3 : i (y ^ M * c ^ (-e)) ∈ adjoinComapUnit i R' v := Algebra.subset_adjoin (Or.inl ⟨_, hz, rfl⟩)
  have hpow : (i y * μ ^ e) ^ M = v ^ e * i (y ^ M * c ^ (-e)) := by
    rw [hid, ← mul_assoc, ← zpow_add₀ hv0, add_neg_cancel, zpow_zero, one_mul]
  have hmem : (i y * μ ^ e) ^ M ∈ adjoinComapUnit i R' v := by
    rw [hpow]
    exact (adjoinComapUnit i R' v).mul_mem (zpow_mem_of_mem_of_inv_mem h1 h2 e) h3
  have hI : IsIntegral (adjoinComapUnit i R' v) ((i y * μ ^ e) ^ M) :=
    isIntegral_algebraMap (R := adjoinComapUnit i R' v) (A := K') (x := ⟨_, hmem⟩)
  exact IsIntegral.of_pow hM hI

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdjoinedComapUnits
