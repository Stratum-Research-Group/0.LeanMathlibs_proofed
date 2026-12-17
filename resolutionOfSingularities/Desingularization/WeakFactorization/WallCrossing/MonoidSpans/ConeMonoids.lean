import Desingularization.WeakFactorization.WallCrossing.LocalizationFacts.NonunitsOfLocalizations
import Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange.Radicals
import Desingularization.WeakFactorization.WallDivisorRadicalEq.WeightedMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCrossing.MonoidSpans
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint C R D)

abbrev coneMonoid : AddSubmonoid (Fin C.dim → ℤ) := T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))

theorem eq_sum_of_mem_closure {s : Fin C.dim → ℤ} (hs : s ∈ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))) :
    (∀ j ∈ T.freeCoords, 0 ≤ s j) ∧ s = ∑ j ∈ T.freeCoords, s j • T.freeGenerator j := by
  classical
  induction hs using AddSubmonoid.closure_induction with
  | mem s hs =>
    obtain ⟨j, hj, rfl⟩ := hs
    have hspec := T.freeGenerator_spec j hj
    refine ⟨fun j' hj' => ?_, ?_⟩
    · by_cases h : j' = j
      · subst h; rw [hspec.2.1]; norm_num
      · rw [hspec.2.2 j' hj' h]
    · rw [Finset.sum_eq_single j]
      · rw [hspec.2.1, one_smul]
      · intro j' hj' hne
        rw [hspec.2.2 j' hj' hne, zero_smul]
      · intro h; exact absurd hj h
  | zero => simp
  | add a b _ _ iha ihb =>
    refine ⟨fun j hj => ?_, ?_⟩
    · simpa using add_nonneg (iha.1 j hj) (ihb.1 j hj)
    · conv_lhs => rw [iha.2, ihb.2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [add_smul]

theorem mem_zero_face_of_eq_zero {x : Fin C.dim → ℤ} (hx : x ∈ coneMonoid T) (h0 : ∀ j ∈ T.freeCoords, x j = 0) : x ∈ T.faceMonoid := by
  obtain ⟨f, hf, c, hc, rfl⟩ := AddSubmonoid.mem_sup.mp hx
  obtain ⟨-, hcs⟩ := eq_sum_of_mem_closure T hc
  have hc0 : c = 0 := by
    rw [hcs]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := h0 j hj
    rw [Pi.add_apply, T.faceMonoid_apply_freeCoords f hf j hj, zero_add] at h1
    rw [h1, zero_smul]
  rw [hc0, add_zero]; exact hf

theorem mem_span_of_nsmul_mem {N : ℕ} (hN : 0 < N) {y : Fin C.dim → ℤ} (hy : N • y ∈ coneMonoid T)
    (hpos : ∀ j ∈ T.freeCoords, 0 ≤ y j) : y ∈ coneMonoid T := by
  classical
  obtain ⟨f, hf, c, hc, hfc⟩ := AddSubmonoid.mem_sup.mp hy
  obtain ⟨-, hcs⟩ := eq_sum_of_mem_closure T hc
  set c' : Fin C.dim → ℤ := ∑ j ∈ T.freeCoords, y j • T.freeGenerator j with hc'
  have hc'mem : c' ∈ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) := by
    refine AddSubmonoid.sum_mem _ fun j hj => ?_
    have hgen : T.freeGenerator j ∈ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) :=
      AddSubmonoid.subset_closure ⟨j, hj, rfl⟩
    have : y j • T.freeGenerator j = (y j).toNat • T.freeGenerator j := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg (hpos j hj)]
    rw [this]; exact AddSubmonoid.nsmul_mem _ hgen _
  have hcj : ∀ j ∈ T.freeCoords, c j = (N : ℤ) * y j := by
    intro j hj
    have := congrFun hfc j
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, T.faceMonoid_apply_freeCoords f hf j hj, zero_add] at this
    rw [this]
  have hNc : N • c' = c := by
    rw [hcs, hc', Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcj j hj, ← natCast_zsmul, smul_smul]
  have hdiff : N • (y - c') ∈ T.faceMonoid := by
    have : N • (y - c') = f := by
      rw [smul_sub, hNc, ← hfc, add_sub_cancel_right]
    rw [this]; exact hf
  have hyc := T.faceMonoid_saturated (y - c') N hN hdiff
  have : y = (y - c') + c' := by abel
  rw [this]
  exact AddSubmonoid.add_mem _ (AddSubmonoid.mem_sup_left hyc) (AddSubmonoid.mem_sup_right hc'mem)

theorem monomial_mem {x : Fin C.dim → ℤ} (hx : x ∈ coneMonoid T) : C.monomial x ∈ R := by
  obtain ⟨p, -, hRp⟩ := T.mem_spec
  rw [hRp]
  refine SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ p ?_
  exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

theorem monomial_nsmul (N : ℕ) (a : Fin C.dim → ℤ) : C.monomial (N • a) = C.monomial a ^ N := by
  simp only [ToricChart.monomial, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem isUnit_left_of_mul {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨-, hne, hinv⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hne
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    field_simp
  rw [this]
  exact R.mul_mem hy hinv

theorem isUnit_monomialOf_one_mem (h1 : (1 : K) ∈ D R) : ∀ q ∈ T.faceMonoid, _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial q) := by
  obtain ⟨a₀, ha₀, hdom, hrad⟩ := T.boundary_radical
  have h1rad : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R (D R) :=
    ⟨R.one_mem, 1, by
      rw [pow_one]
      exact Submodule.subset_span h1⟩
  rw [hrad] at h1rad
  obtain ⟨-, n, hn⟩ := h1rad
  rw [one_pow] at hn
  have hspan : (1 : K) ∈ Submodule.span R ({C.monomial a₀} : Set K) := hn
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hspan
  have hm0 : C.monomial a₀ ≠ 0 := by
    simp only [ToricChart.monomial]; exact Units.ne_zero _
  have hmR : C.monomial a₀ ∈ R := monomial_mem T (AddSubmonoid.mem_sup_left ha₀)
  have hminv : (C.monomial a₀)⁻¹ ∈ R := by
    have hrm : (r : K) * C.monomial a₀ = 1 := by rw [← hr]; rfl
    have : (C.monomial a₀)⁻¹ = r := by
      exact (eq_inv_of_mul_eq_one_left hrm).symm
    rw [this]; exact r.2
  intro q hq
  obtain ⟨N, hN⟩ := hdom q hq
  have hsplit : C.monomial (N • a₀) = C.monomial q * C.monomial (N • a₀ - q) := by
    simp only [ToricChart.monomial, ← Units.val_mul, ← map_mul, ← ofAdd_add, add_sub_cancel]
  have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial (N • a₀)) := by
    rw [monomial_nsmul]
    exact ⟨R.pow_mem hmR N, pow_ne_zero N hm0, by rw [← inv_pow]; exact R.pow_mem hminv N⟩
  rw [hsplit] at hunit
  exact isUnit_left_of_mul (monomial_mem T (AddSubmonoid.mem_sup_left hq))
    (monomial_mem T (AddSubmonoid.mem_sup_left hN)) hunit

end Desingularization.WeakFactorization.WallCrossing.MonoidSpans
