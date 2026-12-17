import Desingularization.WeakFactorization.ChamberCharts.LogChartsOfBases
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood Desingularization.WeakFactorization.ToricTowers Desingularization.WeakFactorization.WallCharts.ToricLogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity IsLocalRing

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {C : Chamber F}

theorem isUnitIn_zpow {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M} {x : M} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (n : ℤ) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  obtain ⟨h1, h2, h3⟩ := hx
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa using R.pow_mem h1 m
    · simpa using pow_ne_zero m h2
    · simpa [inv_pow] using R.pow_mem h3 m
  · refine ⟨?_, ?_, ?_⟩
    · simpa [zpow_neg, inv_pow] using R.pow_mem h3 m
    · simpa using pow_ne_zero m h2
    · simpa using R.pow_mem h1 m

private theorem span_eq_maximalIdeal_of_nonUnits_eq {M : Type u} [Field M] [Algebra k M] (R : Subalgebra k M) [IsLocalRing R]
    {c : ℕ} (z : Fin c → M) (hz : ∀ j, z j ∈ R)
    (hmax : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R (Set.range z)) :
    Ideal.span (Set.range fun j => (⟨z j, hz j⟩ : R)) = IsLocalRing.maximalIdeal R := by
  ext x
  have key : x ∈ Ideal.span (Set.range fun j => (⟨z j, hz j⟩ : R)) ↔
      (x : M) ∈ _root_.Desingularization.LogRegularModels.spanIn R (Set.range z) := by
    have hmap : Submodule.span R (Set.range z) =
        Submodule.map (Algebra.linearMap R M) (Ideal.span (Set.range fun j => (⟨z j, hz j⟩ : R))) := by
      change _ = Submodule.map _ (Submodule.span R _)
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [SetLike.mem_coe, hmap, Submodule.mem_map]
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y = x := Subtype.ext hyx
      rwa [← hyx']
  rw [key, ← hmax, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  unfold _root_.Desingularization.LogRegularModels.nonUnits
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, hn⟩ hu
    apply hn
    obtain ⟨u, rfl⟩ := hu
    have hne : ((u : R) : M) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
    refine ⟨(u : R).2, hne, ?_⟩
    have h1 : (((u⁻¹ : Rˣ) : R) : M) * ((u : R) : M) = 1 := by
      rw [← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
    rw [← eq_inv_of_mul_eq_one_left h1]
    exact ((u⁻¹ : Rˣ) : R).2
  · intro hx
    refine ⟨x.2, fun ⟨_, h2, h3⟩ => hx ?_⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, h3⟩, Subtype.ext ?_⟩
    simp [h2]

namespace OverPoint
variable {R1 R0 : Subalgebra k K} (o : OverPoint F Wd C R1 R0) {Ch : ToricChart k K}
variable (hadj : Wd.minus = C ∨ Wd.plus = C) (hd : _root_.Desingularization.LogRegularModels.Dominates R1 R0) (hCh : Ch.IsChartAt F Wd R0)
include hadj hd hCh o

theorem snc_of_unit_of_degree_one [Desingularization.PerfectBaseField k]
    (hf : ∀ A ∈ C.charts, R1 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1) : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (chamberBoundaryIdeal F C) R1 := by
  classical
  obtain ⟨t, htA, ht0, htA', ht1⟩ := hf o.chartAlgebra o.chartAlgebra_mem_charts o.base_mem_spec
  have hle : o.chartAlgebra ≤ o.localAlgebra := le_of_mem_spec o.localAlgebra_mem_spec
  obtain ⟨g, hg⟩ : ∃ g, t = F.embedding g * F.gradingElement ^ (1 : ℤ) :=
    (F.mem_grading_iff 1 t).1 ht1
  have hu : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (F.embedding g * F.gradingElement ^ (1 : ℤ)) :=
    hg ▸ ⟨hle htA, ht0, hle htA'⟩
  obtain ⟨κ1, ⟨hκC, hκw⟩, hκneg, hκu⟩ := o.exists_isUnitIn_gradedMonomial hadj hd hCh hu
  have hκ0 : ∀ j ∈ WeightZeroBasis.freeIndices Ch (o.invertedIndices Ch), κ1 j = 0 := by
    intro j hj
    rw [WeightZeroBasis.mem_freeIndices] at hj
    have h1 := hκC j hj.1 hj.2
    have h2 := hκneg j hj.1 hj.2
    simp only [Pi.neg_apply] at h2
    omega
  let T := WeightZeroBasis.invariantBasis hκ0 hκw
  have hT : T.exponentSet = {m | m ∈ Ch.invertedCone (o.invertedIndices Ch) ∧ Ch.weight m = 0} :=
    WeightZeroBasis.invariantBasis_monoid_eq hκ0 hκw
  have hP0 : ∀ m ∈ Ch.exponentCone, Ch.weight m = 0 → m ∈ T.exponentSet := by
    intro m hm hw0
    rw [hT]
    exact ⟨fun j hj _ => hm j hj, hw0⟩
  have hloc : R1 ∈ _root_.Desingularization.LogRegularModels.spec (Ch.adjoinMonomials T.exponentSet) := by
    rw [hT]
    exact o.base_mem_spec_coneAlgebra hadj hd hCh
  obtain ⟨A, d, W, hC, hL, hR1⟩ := exists_log_chart_of_basis k hCh.1 hCh.2.2.2.2 T hP0 hloc
  have hwzv_mem : ∀ j, WeightZeroBasis.weightZeroVector Ch κ1 j ∈ weightSlice Ch (o.invertedIndices Ch) 0 := by
    intro j
    refine ⟨fun i hi hiI => ?_, WeightZeroBasis.weight_weightZeroVector hκ0 hκw j⟩
    rw [WeightZeroBasis.weightZeroVector_apply hκ0 ((WeightZeroBasis.mem_freeIndices).2 ⟨hi, hiI⟩)]
    split_ifs <;> norm_num
  have hnu : ∀ j ∈ WeightZeroBasis.freeIndices Ch (o.invertedIndices Ch),
      Ch.monomial (WeightZeroBasis.weightZeroVector Ch κ1 j) ∈ _root_.Desingularization.LogRegularModels.nonUnits R1 := by
    intro j hj
    refine ⟨o.monomial_mem_base hadj hd hCh (hwzv_mem j), fun hunit => ?_⟩
    have hL1 := o.isUnitIn_embedding hadj hd hCh hunit
    rw [← gradedMonomial_of_weight_eq_zero F Ch (WeightZeroBasis.weight_weightZeroVector hκ0 hκw j)] at hL1
    have hsplit : (Pi.single j 1 : Fin Ch.dim → ℤ) = WeightZeroBasis.weightZeroVector Ch κ1 j + Ch.coordWeight j • κ1 := by
      simp [WeightZeroBasis.weightZeroVector]
    have hL2 : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (gradedMonomial F Ch (Pi.single j 1)) := by
      rw [hsplit, gradedMonomial_add, liftedMonomial_zsmul]
      obtain ⟨a1, a2, a3⟩ := hL1
      obtain ⟨b1, b2, b3⟩ := isUnitIn_zpow hκu (Ch.coordWeight j)
      refine ⟨mul_mem a1 b1, mul_ne_zero a2 b2, ?_⟩
      rw [mul_inv]
      exact mul_mem a3 b3
    rw [WeightZeroBasis.mem_freeIndices] at hj
    apply hj.2
    unfold OverPoint.invertedIndices
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj.1, hL2⟩
  have hyform : ∀ l, ∃ j ∈ WeightZeroBasis.freeIndices Ch (o.invertedIndices Ch),
      Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charValueOnBasisSnd
        (fun m : Ch.weightHom.ker => Ch.monomial m) (basisEquiv T) l = Ch.monomial (WeightZeroBasis.weightZeroVector Ch κ1 j) := by
    intro l
    unfold Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charValueOnBasisSnd
    rw [basisEquiv_symm_single, indexEquiv_inr]
    rcases h : splitEquiv T l with i | u
    · exact ⟨_, WeightZeroBasis.mem_of_mem_firstPart (WeightZeroBasis.basisIndex_mem_firstPart i), rfl⟩
    · exact ⟨_, WeightZeroBasis.mem_of_mem_secondPart u.2, rfl⟩
  have hy : ∀ l, Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charValueOnBasisSnd
      (fun m : Ch.weightHom.ker => Ch.monomial m) (basisEquiv T) l ∈ _root_.Desingularization.LogRegularModels.nonUnits R1 := by
    intro l
    obtain ⟨j, hj, hyj⟩ := hyform l
    rw [hyj]
    exact hnu j hj
  obtain ⟨c', z, b', hzb, hzR, hmax, hreg, hdim⟩ := regular_of_log_chart k _ _ _ W hL hR1 hy
  haveI : IsLocalRing R1 := inferInstance
  
  let bvec : Fin Ch.dim → ℤ := ∑ i : Fin T.numCoords, WeightZeroBasis.weightZeroVector Ch κ1 (WeightZeroBasis.basisIndex i)
  have hbfree : ∀ j ∈ WeightZeroBasis.freeIndices Ch (o.invertedIndices Ch),
      bvec j = ∑ i : Fin T.numCoords, if j = WeightZeroBasis.basisIndex i then 1 else 0 := by
    intro j hj
    simp only [bvec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact WeightZeroBasis.weightZeroVector_apply hκ0 hj
  have hbB : ∀ j ∈ WeightZeroBasis.boundaryIndices Ch (o.invertedIndices Ch), bvec j = 1 := by
    intro j hj
    rw [hbfree j (WeightZeroBasis.mem_of_mem_firstPart hj)]
    let i0 : Fin T.numCoords := (WeightZeroBasis.boundaryIndices Ch (o.invertedIndices Ch)).equivFin ⟨j, hj⟩
    have hi0 : WeightZeroBasis.basisIndex (Ch := Ch) (Inv := o.invertedIndices Ch) i0 = j := by
      simp [i0, WeightZeroBasis.basisIndex]
    rw [Finset.sum_eq_single i0]
    · simp [hi0]
    · intro i _ hi
      rw [if_neg]
      intro h
      exact hi (WeightZeroBasis.basisIndex_injective (h.symm.trans hi0.symm))
    · simp
  have hbI : ∀ j ∈ WeightZeroBasis.interiorIndices Ch (o.invertedIndices Ch), bvec j = 0 := by
    intro j hj
    rw [hbfree j (WeightZeroBasis.mem_of_mem_secondPart hj)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro h
    exact WeightZeroBasis.firstPart_secondPart_ne (WeightZeroBasis.basisIndex_mem_firstPart i) hj h.symm
  have hbfree' : ∀ j : Fin Ch.dim, (j : ℕ) < Ch.numPolynomialCoords → j ∉ o.invertedIndices Ch →
      (j ∈ WeightZeroBasis.boundaryIndices Ch (o.invertedIndices Ch) ∧ bvec j = 1) ∨
      (j ∈ WeightZeroBasis.interiorIndices Ch (o.invertedIndices Ch) ∧ bvec j = 0) := by
    intro j hj hjI
    have hfree : j ∈ WeightZeroBasis.freeIndices Ch (o.invertedIndices Ch) := WeightZeroBasis.mem_freeIndices.2 ⟨hj, hjI⟩
    rw [WeightZeroBasis.eq_firstPart_union_secondPart, Finset.mem_union] at hfree
    rcases hfree with h | h
    · exact Or.inl ⟨h, hbB j h⟩
    · exact Or.inr ⟨h, hbI j h⟩
  have hw0 : Ch.weight (0 : Fin Ch.dim → ℤ) = 0 := by
    unfold ToricChart.weight
    exact map_zero _
  have hbw : Ch.weight bvec = 0 := by
    refine Finset.sum_induction _ (fun m => Ch.weight m = 0) (fun a b ha hb => ?_) hw0
      (fun i _ => WeightZeroBasis.weight_weightZeroVector hκ0 hκw _)
    rw [Desingularization.WeakFactorization.ChamberResolution.weight_add, ha, hb, add_zero]
  have hbBEO : bvec ∈ Ch.boundaryExponentsOff (Ch.invertedCone (o.invertedIndices Ch)) (o.invertedIndices Ch) := by
    refine ⟨fun j hj hjI => ?_, hbw, fun j hj hjI => ?_⟩
    · rcases hbfree' j hj hjI with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
    · rw [hbB j (WeightZeroBasis.mem_boundaryIndices.2 ⟨hj, hjI⟩)]
      norm_num
  have hmadd : ∀ a b : Fin Ch.dim → ℤ, Ch.monomial (a + b) = Ch.monomial a * Ch.monomial b := by
    intro a b
    unfold ToricChart.monomial
    rw [ofAdd_add, map_mul, Units.val_mul]
  have hspanEq : Submodule.span R1 (Ch.monomial '' Ch.boundaryExponentsOff (Ch.invertedCone (o.invertedIndices Ch)) (o.invertedIndices Ch)) =
      Submodule.span R1 {Ch.monomial bvec} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨hmC, hmw, hmB⟩ := hm
      have hsub : m - bvec ∈ weightSlice Ch (o.invertedIndices Ch) 0 := by
        refine ⟨fun j hj hjI => ?_, ?_⟩
        · rw [Pi.sub_apply]
          rcases hbfree' j hj hjI with ⟨hjB, h⟩ | ⟨-, h⟩
          · have := hmB j (WeightZeroBasis.mem_boundaryIndices.1 hjB).1 hjI
            rw [h]
            omega
          · have := hmC j hj hjI
            rw [h]
            omega
        · have : Ch.weight (m - bvec) = Ch.weight m - Ch.weight bvec := by
            unfold ToricChart.weight
            exact map_sub _ _ _
          rw [this, hmw, hbw, sub_zero]
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨⟨Ch.monomial (m - bvec), o.monomial_mem_base hadj hd hCh hsub⟩, ?_⟩
      show Ch.monomial (m - bvec) * Ch.monomial bvec = Ch.monomial m
      rw [← hmadd, sub_add_cancel]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨bvec, hbBEO, rfl⟩
  
  let S : Finset (Fin c') := (Finset.univ.map (Fin.castAddEmb T.UnitIndex.card)).map b'
  have hycast : ∀ i : Fin T.numCoords,
      Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charValueOnBasisSnd
        (fun m : Ch.weightHom.ker => Ch.monomial m) (basisEquiv T) (Fin.castAdd T.UnitIndex.card i) =
        Ch.monomial (WeightZeroBasis.weightZeroVector Ch κ1 (WeightZeroBasis.basisIndex i)) := by
    intro i
    unfold Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charValueOnBasisSnd
    rw [basisEquiv_symm_single, indexEquiv_inr]
    have hs : splitEquiv T (Fin.castAdd T.UnitIndex.card i) = Sum.inl i := by
      simp [splitEquiv]
    rw [hs]
    rfl
  have hprod : ((∏ j ∈ S, (⟨z j, hzR j⟩ : R1) : R1) : K) = Ch.monomial bvec := by
    rw [SubmonoidClass.coe_finsetProd]
    simp only [S, Finset.prod_map]
    simp only [Fin.castAddEmb_apply, hzb, hycast]
    rw [monomial_finset_sum]
  have hrad : _root_.Desingularization.LogRegularModels.radical R1 (chamberBoundaryIdeal F C R1) =
      _root_.Desingularization.LogRegularModels.radical R1 {((∏ j ∈ S, (⟨z j, hzR j⟩ : R1) : R1) : K)} := by
    rw [o.radical_divisorIdeal_eq hadj hd hCh, hprod]
    unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn
    rw [hspanEq, Submodule.span_eq]
  exact snc_of_span_eq_maximalIdeal (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k)
    (chamberBoundaryIdeal F C) R1 ⟨A, hL.1, hR1⟩ (fun j => (⟨z j, hzR j⟩ : R1)) S
    (span_eq_maximalIdeal_of_nonUnits_eq R1 z hzR hmax) hdim hrad

end OverPoint

end Desingularization.WeakFactorization.ChamberCharts
