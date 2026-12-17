import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizationConditions
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem normalization_le_of_isValuationSubalgebra (B : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {O V : Subalgebra k K} (hV : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra V) (hOV : O ≤ V) :
    Desingularization.LogRegularModels.normalization O ≤ V := by
  unfold Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact (B.normal_val.1 hx) V hV hOV

theorem mem_spec_and_isUnitIn_of_mem_spec_away (B : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {O R : Subalgebra k K} {g : K} (hg : g ∈ O) (hg0 : g ≠ 0)
    (hR : R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away O g)) : R ∈ Desingularization.LogRegularModels.spec O ∧ Desingularization.LogRegularModels.IsUnitIn R g := by
  obtain ⟨hloc, hle, hfr⟩ := B.spec_iff.1 hR
  have hOa : O ≤ Desingularization.SemistableReduction.BirationalAlgebra.away O g := fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hgi : g⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away O g := Algebra.subset_adjoin (Set.mem_union_right _ rfl)
  have hOR : O ≤ R := le_trans hOa hle
  have hgiR : g⁻¹ ∈ R := hle hgi
  have hgR : g ∈ R := hOR hg
  have hpowi : ∀ m : ℕ, (g⁻¹) ^ m ∈ R := fun m => R.pow_mem hgiR m
  refine ⟨B.spec_iff.2 ⟨hloc, hOR, ?_⟩, ⟨hgR, hg0, hgiR⟩⟩
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
  obtain ⟨m, hm⟩ := (B.mem_away hg hg0).1 ha
  obtain ⟨n, hn⟩ := (B.mem_away hg hg0).1 hb
  obtain ⟨hbR, hb0, hbiR⟩ := hbU
  refine ⟨g ^ n * (g ^ m * a), O.mul_mem (O.pow_mem hg n) hm,
    g ^ m * (g ^ n * b), O.mul_mem (O.pow_mem hg m) hn,
    ⟨hOR (O.mul_mem (O.pow_mem hg m) hn), ?_, ?_⟩, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ hg0) (mul_ne_zero (pow_ne_zero _ hg0) hb0)
  · have hinv : (g ^ m * (g ^ n * b))⁻¹ = (g⁻¹) ^ m * ((g⁻¹) ^ n * b⁻¹) := by
      rw [mul_inv, mul_inv, inv_pow, inv_pow]
    rw [hinv]
    exact R.mul_mem (hpowi m) (R.mul_mem (hpowi n) hbiR)
  · have hgm : g ^ m ≠ 0 := pow_ne_zero _ hg0
    have hgn : g ^ n ≠ 0 := pow_ne_zero _ hg0
    field_simp

theorem exists_pow_mul_mem_of_mem_normalization (B : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {O : Subalgebra k K} {c T : Set K} (hcO : c ⊆ O)
    (hyp : ∀ R ∈ Desingularization.LogRegularModels.spec O, (∃ g ∈ c, Desingularization.LogRegularModels.IsUnitIn R g) → ∀ z : K, IsIntegral R z → z ∈ R)
    (hT : T ⊆ Desingularization.LogRegularModels.normalization O) {g : K} (hg : g ∈ c) {t : K} (ht : t ∈ T) :
    ∃ n : ℕ, g ^ n * t ∈ O := by
  by_cases hg0 : g = 0
  · exact ⟨1, by simp [hg0]⟩
  have hgO : g ∈ O := hcO hg
  have hta : t ∈ Desingularization.SemistableReduction.BirationalAlgebra.away O g := by
    rw [B.mem_local]
    intro R hR
    obtain ⟨hRO, hU⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizationConditions.mem_spec_and_isUnitIn_of_mem_spec_away B hgO hg0 hR
    have hOR : O ≤ R := (B.spec_iff.1 hRO).2.1
    refine hyp R hRO ⟨g, hg, hU⟩ t ?_
    refine B.normal_val.2 fun V hV hRV => ?_
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizationConditions.normalization_le_of_isValuationSubalgebra B hV (le_trans hOR hRV) (hT ht)
  exact (B.mem_away hgO hg0).1 hta

end Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.NormalizationConditions
