import Desingularization.WeakFactorization.ChamberCharts.OverPoint.UnitGradedMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {C : Chamber F}

noncomputable def boundaryExponent (Ch : ToricChart k K) : Fin Ch.dim → ℤ := by
  classical exact ∑ j ∈ Finset.univ.filter (fun j : Fin Ch.dim => (j : ℕ) < Ch.numBoundaryCoords), Pi.single j 1

theorem boundaryExponent_apply (Ch : ToricChart k K) (i : Fin Ch.dim) : boundaryExponent Ch i = if (i : ℕ) < Ch.numBoundaryCoords then 1 else 0 := by
  classical
  unfold boundaryExponent
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

theorem gradedMonomial_boundaryExponent (F : GradedExtension k K L) (Ch : ToricChart k K) : gradedMonomial F Ch (boundaryExponent Ch) =
    ∏ j ∈ Finset.univ.filter (fun j : Fin Ch.dim => (j : ℕ) < Ch.numBoundaryCoords), F.embedding (Ch.monomial (Pi.single j 1)) * F.gradingElement ^ Ch.coordWeight j := by
  classical
  unfold boundaryExponent
  rw [gradedMonomial_sum]
  refine Finset.prod_congr (by congr) (fun j _ => ?_)
  unfold gradedMonomial; rw [Desingularization.WeakFactorization.ChamberResolution.weight_single]

theorem boundaryExponent_mem_invertedCone (Ch : ToricChart k K) (Inv : Finset (Fin Ch.dim)) : boundaryExponent Ch ∈ Ch.invertedCone Inv := by
  intro i _ _; rw [boundaryExponent_apply]; split_ifs <;> norm_num

namespace OverPoint
variable {R1 R0 : Subalgebra k K} (o : OverPoint F Wd C R1 R0) {Ch : ToricChart k K}
variable (hadj : Wd.minus = C ∨ Wd.plus = C) (hd : _root_.Desingularization.LogRegularModels.Dominates R1 R0) (hCh : Ch.IsChartAt F Wd R0)
include hadj hd hCh o

theorem radical_divisor_eq [Desingularization.PerfectBaseField k] {R' : Subalgebra k L} (hR' : R' ∈ C.base) (hle : R1 ≤ F.degreeZero R') :
    _root_.Desingularization.LogRegularModels.radical R' (C.boundary R') = _root_.Desingularization.LogRegularModels.radical R' {gradedMonomial F Ch (boundaryExponent Ch)} := by
  rw [chamber_divisor_eq hadj, gradedMonomial_boundaryExponent]
  exact hCh.2.2.1 o.wallChartAlgebra o.wallChartAlgebra_mem_charts o.wallBase_mem_spec R' (o.mem_spec_wallChartAlgebra (mem_wall_of_mem_chamber hadj hR') (hd.1.trans hle)) (hd.1.trans hle)

theorem radical_divisorIdeal_eq [Desingularization.PerfectBaseField k] : _root_.Desingularization.LogRegularModels.radical R1 (chamberBoundaryIdeal F C R1) =
    _root_.Desingularization.LogRegularModels.radical R1 (_root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' Ch.boundaryExponentsOff (Ch.invertedCone (o.invertedIndices Ch)) (o.invertedIndices Ch))) := by
  classical
  set Inv := o.invertedIndices Ch with hInv
  set B := Ch.boundaryExponentsOff (Ch.invertedCone Inv) Inv with hB
  have hBR1 : Ch.monomial '' B ⊆ R1 := by
    rintro _ ⟨m, hm, rfl⟩; exact o.monomial_mem_base hadj hd hCh ⟨hm.1, hm.2.1⟩
  have hYR1 : _root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' B) ⊆ R1 := span_subset_of_le le_rfl hBR1
  have hXR1 : chamberBoundaryIdeal F C R1 ⊆ R1 := fun g hg => hg.1
  have hσw : ∀ i : Fin Ch.dim, (i : ℕ) < Ch.numBoundaryCoords → boundaryExponent Ch i = 1 := fun i hi => by rw [boundaryExponent_apply, if_pos hi]
  apply Set.Subset.antisymm
  · apply Desingularization.WeakFactorization.ChamberResolution.radical_subset_of_subset hXR1 hYR1
    intro g hg
    refine ⟨hg.1, ?_⟩
    have h1 := hg.2 o.chartAlgebra o.chartAlgebra_mem_charts o.base_mem_spec o.localAlgebra o.localAlgebra_mem_spec (le_of_eq o.contraction_localAlgebra.symm)
    rw [o.radical_divisor_eq hadj hd hCh o.localAlgebra_mem_chamber (le_of_eq o.contraction_localAlgebra.symm)] at h1
    obtain ⟨-, n, hn⟩ := h1
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 hn
    rw [Subalgebra.smul_def] at hy
    have hyv : (y : L) = F.embedding (g ^ n / Ch.monomial (boundaryExponent Ch)) * F.gradingElement ^ (-Ch.weight (boundaryExponent Ch)) := by
      have hx0 := gradedMonomial_ne_zero F Ch (boundaryExponent Ch)
      have e1 : (y : L) = (F.embedding g) ^ n * (gradedMonomial F Ch (boundaryExponent Ch))⁻¹ := by
        rw [← hy, smul_eq_mul, mul_inv_cancel_right₀ hx0]
      rw [e1]; unfold gradedMonomial
      rw [map_div₀, map_pow, zpow_neg, mul_inv]
      ring
    have hyR : F.embedding (g ^ n / Ch.monomial (boundaryExponent Ch)) * F.gradingElement ^ (-Ch.weight (boundaryExponent Ch)) ∈ o.localAlgebra := hyv ▸ y.2
    obtain ⟨c, -, hcU, hcg⟩ := o.exists_unit_mul_mem_span hadj hd hCh hyR
    have hsh : ∀ x ∈ weightSlice Ch Inv (-Ch.weight (boundaryExponent Ch)), x + boundaryExponent Ch ∈ B := by
      intro x hx
      refine ⟨Desingularization.WeakFactorization.ChamberResolution.add_mem_invertedCone Ch hx.1 (boundaryExponent_mem_invertedCone Ch Inv), by rw [Desingularization.WeakFactorization.ChamberResolution.weight_add, hx.2]; ring,
        fun i hi hiI => ?_⟩
      rw [Pi.add_apply, hσw i hi]
      have := hx.1 i (lt_of_lt_of_le hi Ch.numBoundaryCoords_le) hiI
      omega
    have h2 := mul_monomial_mem_span Ch R0 hsh hcg
    have hb0 := Desingularization.WeakFactorization.FreeFactorSplitting.monomial_ne_zero Ch (boundaryExponent Ch)
    have e : g ^ n = c⁻¹ * (c * (g ^ n / Ch.monomial (boundaryExponent Ch)) * Ch.monomial (boundaryExponent Ch)) := by
      field_simp [hcU.2.1]
    refine ⟨n, Submodule.subset_span ?_⟩
    rw [e]
    exact mul_mem_span hcU.2.2 (span_mono_ring hd.1 h2)
  · apply Desingularization.WeakFactorization.ChamberResolution.radical_subset_of_subset hYR1 hXR1
    have hsub : Ch.monomial '' B ⊆ chamberBoundaryIdeal F C R1 := by
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨hBR1 ⟨m, hm, rfl⟩, fun A2 hA2 _ R' hR' hle => ?_⟩
      have hR'B : R' ∈ C.base := by
        obtain ⟨-, -, hBe, -, -, -⟩ := C.cover
        rw [hBe]; simp only [Set.mem_iUnion]; exact ⟨A2, hA2, hR'⟩
      rw [o.radical_divisor_eq hadj hd hCh hR'B hle]
      refine ⟨hle (hBR1 ⟨m, hm, rfl⟩), 1, ?_⟩
      have hms : m - boundaryExponent Ch ∈ Ch.invertedCone Inv := by
        intro i hi hiI
        rw [Pi.sub_apply, boundaryExponent_apply]
        split_ifs with hns
        · have := hm.2.2 i hns hiI; omega
        · have := hm.1 i hi hiI; omega
      obtain ⟨g', hg', a, ha, -, e⟩ := o.exists_eq_unit_mul_of_hasWeight (o.gradedMonomial_mem hadj hd hCh hms) (hasWeight_gradedMonomial F Ch _)
      have hR'A : R' ∈ _root_.Desingularization.LogRegularModels.spec o.chartAlgebra := mem_spec_of_mem_chamber o.chartAlgebra_mem_charts hR'B ((le_of_mem_spec o.base_mem_spec).trans hle)
      have hz : gradedMonomial F Ch (m - boundaryExponent Ch) ∈ R' := by
        rw [e]; exact R'.mul_mem (hle hg'.1) (le_of_mem_spec hR'A ha)
      have e2 : F.embedding (Ch.monomial m) = gradedMonomial F Ch (m - boundaryExponent Ch) * gradedMonomial F Ch (boundaryExponent Ch) := by
        rw [← gradedMonomial_add, sub_add_cancel, gradedMonomial_of_weight_eq_zero F Ch hm.2.1]
      rw [pow_one, e2]
      exact Submodule.mem_span_singleton.2 ⟨⟨_, hz⟩, rfl⟩
    intro f hf
    refine ⟨hYR1 hf, 1, ?_⟩
    rw [pow_one]
    exact Submodule.span_mono hsub hf

theorem exists_unit_weight_one [Desingularization.PerfectBaseField k] (h1 : (1 : K) ∈ chamberBoundaryIdeal F C R1) :
    ∃ κ1, κ1 ∈ Ch.invertedCone (o.invertedIndices Ch) ∧ -κ1 ∈ Ch.invertedCone (o.invertedIndices Ch) ∧ Ch.weight κ1 = 1 := by
  have h := h1.2 o.chartAlgebra o.chartAlgebra_mem_charts o.base_mem_spec o.localAlgebra o.localAlgebra_mem_spec (le_of_eq o.contraction_localAlgebra.symm)
  rw [map_one] at h
  obtain ⟨-, n, hn⟩ := h
  rw [one_pow] at hn
  obtain ⟨-, hch, hBe, -, -, -⟩ := C.cover
  obtain ⟨S, -, -, -, hS⟩ := C.isIdeal_boundary o.chartAlgebra (hch o.chartAlgebra o.chartAlgebra_mem_charts).1 (fun R hR => by
    rw [hBe]; simp only [Set.mem_iUnion]; exact ⟨o.chartAlgebra, o.chartAlgebra_mem_charts, hR⟩)
  have hD : C.boundary o.localAlgebra = _root_.Desingularization.LogRegularModels.spanIn o.localAlgebra S := hS o.localAlgebra o.localAlgebra_mem_spec
  have h1D : (1 : L) ∈ C.boundary o.localAlgebra := by
    rw [hD] at hn ⊢
    unfold _root_.Desingularization.LogRegularModels.spanIn at hn ⊢
    rwa [Submodule.span_eq] at hn
  obtain ⟨t, ht1, htU⟩ := C.exists_degree_one_unit_of_boundary o.localAlgebra o.localAlgebra_mem_chamber h1D
  obtain ⟨g, rfl⟩ := Desingularization.WeakFactorization.ChamberResolution.mem_degree_iff.1 ht1
  obtain ⟨m, hm, hnm, -⟩ := o.exists_isUnitIn_gradedMonomial hadj hd hCh htU
  exact ⟨m, hm.1, hnm, hm.2⟩

end OverPoint

end Desingularization.WeakFactorization.ChamberCharts
