import Desingularization.WeakFactorization.ChamberResolution.ToricPointsOfChamberModels
import Desingularization.WeakFactorization.WeightedModels.WeightIdealProduct
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

theorem dominates_trans {k K : Type u} [Field k] [Field K] [Algebra k K] {A B C : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates A B)
    (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C := by
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem sum_puncturedInterval (N : ℕ) : ∑ l ∈ puncturedInterval N, l = 0 := by
  have h := Finset.sum_erase (Finset.Ioo (-(N : ℤ)) N) (f := fun l : ℤ => l) (a := 0) rfl
  rw [puncturedInterval]
  exact h.trans (sum_Ioo_neg_eq_zero N)

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {C : Chamber F} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I}

theorem chamberSpace_eq_blowup (hadj : Wd.minus = C ∨ Wd.plus = C) : ∃ J, C.space = _root_.Desingularization.LogRegularModels.normalizedBlowup Wd.space J := by
  rcases hadj with h | h
  · subst h
    exact ⟨_, Wd.minus_space⟩
  · subst h
    exact ⟨_, Wd.plus_space⟩

theorem below [Desingularization.PerfectBaseField k] (hadj : Wd.minus = C ∨ Wd.plus = C) {R1 : Subalgebra k K} (hR1 : R1 ∈ C.space) :
    ∃ R0 ∈ Wd.space, _root_.Desingularization.LogRegularModels.Dominates R1 R0 := by
  obtain ⟨J, hJ⟩ := chamberSpace_eq_blowup hadj
  rw [hJ] at hR1
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR1
  exact ⟨R, hR, hd⟩

theorem exists_chamberPoint (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k] (hadj : Wd.minus = C ∨ Wd.plus = C)
    {R1 R0 : Subalgebra k K} (hR1 : R1 ∈ C.space) (hR0 : R0 ∈ Wd.space) (hd : _root_.Desingularization.LogRegularModels.Dominates R1 R0) {Ch : ToricChart k K}
    (hCh : Ch.IsChartAt F Wd R0) : ∃ Inv : Finset (Fin Ch.dim), IsChamberChartPoint F C Ch R1 Inv ∧
      (∀ s : ℤ, (s = 1 ∧ Wd.plus = C ∨ s = -1 ∧ Wd.minus = C) →
        (∃ κ ∈ Ch.exponentCone, -κ ∈ Ch.invertedCone Inv ∧ Ch.weight κ = s * Wd.weightBound) ∧
        ∃ j0 : Fin Ch.dim, ((j0 : ℕ) < Ch.numPolynomialCoords ∧ j0 ∈ Inv ∧ 0 < s * Ch.coordWeight j0) ∨ Ch.numPolynomialCoords ≤ (j0 : ℕ)) ∧
      ((1 : K) ∈ chamberBoundaryIdeal F C R1 → ∀ S : Finset ℤ, ∑ l ∈ S, l = 0 → (1 : K) ∈ idealProduct (weightIdeal F C.charts) S R1) ∧
      ((∀ A ∈ C.charts, R1 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) → ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1) → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (chamberBoundaryIdeal F C) R1) := by
  have : PerfectField k := Desingularization.PerfectBaseField.perfect
  obtain ⟨Inv, h1, h2, h3, h4, h5, h6, h7⟩ := hCC F Y I Wd C hadj R1 hR1 R0 hR0 hd Ch hCh
  refine ⟨Inv, ⟨h1, h2, h3, h4⟩, h5, fun hone S hS => ?_, h7⟩
  obtain ⟨κ1, hκ1, hκ1', hw⟩ := h6 hone
  have hg : ∀ l ∈ S, Ch.monomial (l • κ1) ∈ weightIdeal F C.charts l R1 := by
    intro l _
    rw [h3 l]
    exact Submodule.subset_span
      ⟨l • κ1, ⟨(zsmul_mem_invertedCone_of_unit hκ1 hκ1' l).1, by rw [weight_zsmul, hw, mul_one]⟩, rfl⟩
  have hprod : (1 : K) = ∏ l ∈ S, Ch.monomial (l • κ1) := by
    have hs := monomial_sum Ch S (fun l => l • κ1)
    rw [← hs, ← Finset.sum_smul, hS, zero_smul]
    simp [ToricChart.monomial]
  exact Submodule.subset_span ⟨fun l => Ch.monomial (l • κ1), hg, hprod⟩

theorem exists_ne_zero_mem_gradedPiece (hCE : NormalizedChartsExist.{u}) (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k] (hadj : Wd.minus = C ∨ Wd.plus = C)
    (l : ℤ) (R1 : Subalgebra k K) (hR1 : R1 ∈ C.space) : ∃ f ∈ weightIdeal F C.charts l R1, f ≠ 0 := by
  have : PerfectField k := Desingularization.PerfectBaseField.perfect
  obtain ⟨R0, hR0, hd⟩ := below hadj hR1
  obtain ⟨N', hN'⟩ := hCE F Y I Wd
  obtain ⟨Ch, hCh, -⟩ := hN' R0 hR0
  obtain ⟨Inv, hP, -⟩ := exists_chamberPoint hCC hadj hR1 hR0 hd hCh
  obtain ⟨f, hf, hf0⟩ := Wd.weightIdeal_ne_zero l R0 hR0
  rw [hCh.2.1 l] at hf
  obtain ⟨m, hm, hml⟩ : ∃ m, m ∈ Ch.exponentCone ∧ Ch.weight m = l := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    have hempty : Ch.monomial '' {m | m ∈ Ch.exponentCone ∧ Ch.weight m = l} = ∅ := by
      ext x
      constructor
      · rintro ⟨m, ⟨h1, h2⟩, -⟩
        exact absurd h2 (hne m h1)
      · intro h
        simp at h
    rw [hempty] at hf
    have hf' : f ∈ Submodule.span (↥R0) (∅ : Set K) := hf
    rw [Submodule.span_empty, Submodule.mem_bot] at hf'
    exact hf0 hf'
  refine ⟨Ch.monomial m, ?_, Units.ne_zero _⟩
  rw [hP.degreeIdeals_eq l]
  exact Submodule.subset_span ⟨m, ⟨cone_subset_invertedCone Ch Inv hm, hml⟩, rfl⟩

theorem isIdeal_gradedProduct (hCE : NormalizedChartsExist.{u}) (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k]
    (hadj : Wd.minus = C ∨ Wd.plus = C) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal C.space (idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C))) := by
  have : PerfectField k := Desingularization.PerfectBaseField.perfect
  exact weight_ideal_product_is_ideal F C.base C.space C.charts C.cover _ (sum_puncturedInterval _)
    (fun l _ R0 hR0 => exists_ne_zero_mem_gradedPiece hCE hCC hadj l R0 hR0)

theorem isIdeal_chamberBoundaryIdeal (hDw : WallDivisorIdealIsIdeal.{u}) (hCE : NormalizedChartsExist.{u}) (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k]
    (hadj : Wd.minus = C ∨ Wd.plus = C) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal C.space (chamberBoundaryIdeal F C) := by
  have : PerfectField k := Desingularization.PerfectBaseField.perfect
  exact hDw F C.base C.space C.charts C.boundary C.cover C.isVariety_base C.isVariety_space C.isIdeal_boundary
    C.invariant_boundary (fun l R0 hR0 => exists_ne_zero_mem_gradedPiece hCE hCC hadj l R0 hR0)

theorem isIdeal_chamberIdeal (hDw : WallDivisorIdealIsIdeal.{u}) (hCE : NormalizedChartsExist.{u}) (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k]
    (hadj : Wd.minus = C ∨ Wd.plus = C) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal C.space (chamberIdeal F C) := by
  exact (_root_.Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties.ops
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (isIdeal_chamberBoundaryIdeal hDw hCE hCC hadj) (isIdeal_gradedProduct hCE hCC hadj)).1

theorem isVariety_chamberModel (hCE : NormalizedChartsExist.{u}) (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k]
    (hadj : Wd.minus = C ∨ Wd.plus = C) :
    _root_.Desingularization.LogRegularModels.IsNormalVariety (chamberModel F C (chamberPeriod F C)) ∧ Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (chamberModel F C (chamberPeriod F C)) C.space := by
  have hvar := _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.var
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    C.isVariety_space (isIdeal_gradedProduct hCE hCC hadj)
  refine ⟨hvar.1, ?_⟩
  intro R hR
  obtain ⟨R1, hR1, -, -, -, -, -, -, hd⟩ := hR
  exact ⟨R1, hR1, hd⟩

theorem good_of_mem_chamberModel (hCE : NormalizedChartsExist.{u}) (hT : ExistsToricPointOnBlowup.{u}) (hG : GoodOfToricPoint.{u}) (hCC : ChamberChartExists.{u})
    [Desingularization.PerfectBaseField k] (hadj : Wd.minus = C ∨ Wd.plus = C) {R : Subalgebra k K}
    (hR : R ∈ chamberModel F C (chamberPeriod F C)) : _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C)) R := by
  have : PerfectField k := Desingularization.PerfectBaseField.perfect
  obtain ⟨R1, hR1, -, -, -, -, -, -, hd1⟩ := id hR
  obtain ⟨R0, hR0, hd0⟩ := below hadj hR1
  obtain ⟨N', hN'⟩ := hCE F Y I Wd
  obtain ⟨Ch, hCh, -⟩ := hN' R0 hR0
  obtain ⟨Inv, hP, -⟩ := exists_chamberPoint hCC hadj hR1 hR0 hd0 hCh
  obtain ⟨T, -⟩ := exists_toricPoint_of_mem_chamberModel hT (isIdeal_gradedProduct hCE hCC hadj) hR hR1 hd1 hR0 hCh hP
  refine hG Ch R _ T ?_
  rw [hCh.1]
  exact hCh.2.2.2.2

theorem goodSet_chamberModel (hDw : WallDivisorIdealIsIdeal.{u}) (hCE : NormalizedChartsExist.{u}) (hT : ExistsToricPointOnBlowup.{u}) (hG : GoodOfToricPoint.{u})
    (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k] (hadj : Wd.minus = C ∨ Wd.plus = C) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver C.space (chamberIdeal F C) (chamberModel F C (chamberPeriod F C)) := by
  exact ⟨C.isVariety_space, isIdeal_chamberIdeal hDw hCE hCC hadj, (isVariety_chamberModel hCE hCC hadj).1,
    (isVariety_chamberModel hCE hCC hadj).2, fun R hR => good_of_mem_chamberModel hCE hT hG hCC hadj hR⟩

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

structure IsResolution (F : GradedExtension k K L) (C : Chamber F) (V : _root_.Desingularization.LogRegularModels.Model k K) (m : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  is_ideal : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (chamberModel F C (chamberPeriod F C)) m
  monomial_ideal : ∀ R ∈ chamberModel F C (chamberPeriod F C), _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C)) m R
  eq_blowup : V = _root_.Desingularization.LogRegularModels.normalizedBlowup (chamberModel F C (chamberPeriod F C)) m
  snc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C)) R
  mem_of_snc : ∀ R ∈ chamberModel F C (chamberPeriod F C), _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C)) R → R ∈ V

theorem exists_isResolution {F : GradedExtension k K L} {C : Chamber F} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I}
    (hDw : WallDivisorIdealIsIdeal.{u}) (hCE : NormalizedChartsExist.{u}) (hT : ExistsToricPointOnBlowup.{u}) (hG : GoodOfToricPoint.{u})
    (hCC : ChamberChartExists.{u}) [Desingularization.PerfectBaseField k] (hadj : Wd.minus = C ∨ Wd.plus = C) :
    ∃ V m, IsResolution F C V m := by
  obtain ⟨V', ⟨m, hm1, hm2, hV'⟩, hsnc, hmem⟩ :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.localToricResolution k K C.space
      (chamberIdeal F C) (chamberModel F C (chamberPeriod F C)) (goodSet_chamberModel hDw hCE hT hG hCC hadj)
  exact ⟨V', m, ⟨hm1, hm2, hV', hsnc, hmem⟩⟩

end

end Desingularization.WeakFactorization.ChamberResolution
