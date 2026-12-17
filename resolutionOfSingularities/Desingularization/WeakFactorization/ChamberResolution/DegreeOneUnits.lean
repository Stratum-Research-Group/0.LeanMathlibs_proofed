import Desingularization.WeakFactorization.ChamberResolution.IndexOneCase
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
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

theorem snc_of_radical_eq {k K : Type u} [Field k] [Field K] [Algebra k K] {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R (π' R)) (hs : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  obtain ⟨C, hC⟩ := hs
  obtain ⟨a₀, ha₀, hn, hr⟩ := C.bdry
  exact ⟨⟨C.r, C.c, C.d, C.e, C.Q, C.y, C.W, C.fg, C.sat, C.gen, C.maxl, C.res, C.sep, C.dim,
    ⟨a₀, ha₀, hn, h.symm.trans hr⟩⟩, hC⟩

theorem resolution_trivial_of_degree_one_unit : ResolutionTrivialOfDegreeOneUnit.{u} := by
  intro k K L _ _ _ _ _ _ hWD hNC hCC F C Y I Wd hWC V m hres hunit
  have : PerfectBaseField k := PerfectBaseField.of_perfectField k
  have hper : chamberPeriod F C = 1 := chamberPeriod_eq_one F C hunit
  have hmodel : chamberModel F C (chamberPeriod F C) = C.space := chamberModel_eq_of_index_one hper
  
  have hsnc : ∀ R ∈ C.space, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings
      (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C)) R := by
    intro R hR
    obtain ⟨J, hJ⟩ := chamberSpace_eq_blowup hWC
    obtain ⟨R0, hR0, hdom⟩ :=
      _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup
        (hJ ▸ hR)
    obtain ⟨N', hN'⟩ := hNC F Y I Wd
    obtain ⟨Ch, hCh, -⟩ := hN' R0 hR0
    obtain ⟨Inv, -, -, -, hs⟩ := exists_chamberPoint hCC hWC hR hR0 hdom hCh
    exact snc_of_radical_eq (radical_chamberIdeal_eq_of_index_one hper hR).symm
      (hs fun A hA _ => hunit A hA)
  have hsub : C.space ⊆ V := fun R hR => hres.mem_of_snc R (hmodel ▸ hR) (hsnc R hR)
  have hvar := C.isVariety_space
  have hm : _root_.Desingularization.LogRegularModels.IsCoherentIdeal C.space m := hmodel ▸ hres.is_ideal
  have hVeq : V = _root_.Desingularization.LogRegularModels.normalizedBlowup C.space m :=
    hmodel ▸ hres.eq_blowup
  have hNBP :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties k
  have hone :=
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal
      (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
      (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
      hvar
  have h1 : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup C.space
      _root_.Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal,
      _root_.Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt
        (_root_.Desingularization.LogRegularModels.pullback C.space m) R := by
    rw [hone]
    exact (hNBP.over_iff hvar hm
      (fun R hR =>
        _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isPoint_of_isNormalVariety
          hvar hR)
      (fun R hR => ⟨R, hR, le_rfl, fun _ hx => hx⟩)).mpr
      (fun R hR => ⟨R, hVeq ▸ hsub hR, le_rfl, fun _ hx => hx⟩)
  have h2 : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup C.space m,
      _root_.Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt
        (_root_.Desingularization.LogRegularModels.pullback C.space
          _root_.Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R := by
    intro R hR
    obtain ⟨R0, hR0, hd⟩ :=
      _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup
        hR
    have hA : Submodule.span R {f : K | ∃ R1 ∈ C.space,
        _root_.Desingularization.LogRegularModels.Dominates R R1 ∧
          f ∈ _root_.Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R1} = 1 :=
      span_eq_one_of_one_mem ⟨R0, hR0, hd, R0.one_mem⟩ (by
        rintro f ⟨R1, -, hd1, hf⟩
        exact hd1.1 hf)
    have hB : Submodule.span R ({1} : Set K) = 1 :=
      span_eq_one_of_one_mem (Set.mem_singleton 1) (Set.singleton_subset_iff.mpr R.one_mem)
    refine ⟨1, ?_⟩
    unfold _root_.Desingularization.LogRegularModels.pullback _root_.Desingularization.LogRegularModels.spanIn
    rw [hA, hB]
  have key := hNBP.eq_of hvar hm
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal
      C.space) h1 h2
  rw [hVeq, key, hone]

end Desingularization.WeakFactorization.ChamberResolution
