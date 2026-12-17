import Desingularization.WeakFactorization.ChamberResolution.ResolutionConditions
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

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_self_of_varieties (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  unfold _root_.Desingularization.LogRegularModels.IsOpenSubspace
  exact ⟨subset_rfl, fun R hR => hV.pt hW hR⟩

theorem le_of_dominates_localization (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R R₁ R' : Subalgebra k K}
    (hR : R ∈ W) (hR₁ : R₁ ∈ W) (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hle : R ≤ R') (hd : _root_.Desingularization.LogRegularModels.Dominates R' R₁) : R ≤ R₁ := by
  obtain ⟨R'', ⟨hs, hdom⟩, -⟩ := hB.centre hl hle
  obtain ⟨hR''W, hRR''⟩ := (hV.gen hW hR).1 hs
  have heq : R'' = R₁ := hV.dom_eq hW hR''W hR₁ hl hdom hd
  rw [← heq]
  exact hRR''

theorem one_mem_span_pow {R : Subalgebra k K} {T : Set K} (h : (1 : K) ∈ T) (d : ℕ) :
    (1 : K) ∈ ((Submodule.span R T ^ d : Submodule R K) : Set K) := by
  have h' : (1 : K) ∈ Submodule.span R T := Submodule.subset_span h
  have hp := Submodule.pow_mem_pow (M := Submodule.span R T) (hx := h') (n := d)
  rw [one_pow] at hp
  exact hp

theorem one_mem_spanIn_mul {R : Subalgebra k K} {T T' : Set K} (h : (1 : K) ∈ T) (h' : (1 : K) ∈ T') :
    (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ T, ∃ b ∈ T', f = a * b} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.subset_span ⟨1, h, 1, h', (mul_one (1 : K)).symm⟩

theorem one_mem_of_isMonoIdeal (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {π m : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hm : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X m)
    {R : Subalgebra k K} (hR : R ∈ X) (hmono : _root_.Desingularization.LogRegularModels.IsMonomialIdeal π m R) (h1 : (1 : K) ∈ π R) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) :
    (1 : K) ∈ m R := by
  obtain ⟨-, hspan, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (isOpenIn_self_of_varieties hV hX) hm hR
  unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at hmono
  rcases (m R ∩ _root_.Desingularization.LogRegularModels.monomials π R).eq_empty_or_nonempty with hne | ⟨x, hxm, hxmon⟩
  · exfalso
    have hfm : f ∈ m R := by
      rw [hT]
      exact Submodule.subset_span hfT
    rw [hmono, hne] at hfm
    apply hf0
    simpa [_root_.Desingularization.LogRegularModels.spanIn] using hfm
  · obtain ⟨-, -, hπ⟩ := hxmon
    obtain ⟨-, n, hn⟩ := hπ h1
    rw [one_pow] at hn
    have hsub : _root_.Desingularization.LogRegularModels.spanIn R {x} ⊆
        _root_.Desingularization.LogRegularModels.spanIn R (m R) :=
      fun y hy => Submodule.span_mono (Set.singleton_subset_iff.mpr hxm) hy
    rw [← hspan]
    exact hsub hn

end

theorem resolution_isBlowup_away_from_divisor : ResolutionIsBlowupAwayFromDivisor.{u} := by
  unfold ResolutionIsBlowupAwayFromDivisor
  intro k K L _ _ _ _ _ _ hWD hNC hCC F C Y I Wd hC V m hres
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  have hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k :=
    Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k :=
    Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k :=
    Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties hB
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k) hV
  have hX : _root_.Desingularization.LogRegularModels.IsNormalVariety C.space := C.isVariety_space
  have hPc := isIdeal_gradedProduct (Wd := Wd) hNC hCC hC
  have hCIc := isIdeal_chamberIdeal (Wd := Wd) hWD hNC hCC hC
  obtain ⟨hMvar, hlies⟩ := isVariety_chamberModel (Wd := Wd) hNC hCC hC
  have hmc := hres.is_ideal
  obtain ⟨d₀, hd⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupComp k hX hPc hmc
  refine ⟨_root_.Desingularization.LogRegularModels.extendByClosure
      (Desingularization.WeakFactorization.chamberModel F C (chamberPeriod F C))
      (mulIdeal (powIdeal (_root_.Desingularization.LogRegularModels.pullback C.space
        (Desingularization.WeakFactorization.idealProduct
          (Desingularization.WeakFactorization.weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)))) d₀) m),
    ?_, ?_, ?_⟩
  · have hopen := isOpenIn_self_of_varieties hV hMvar
    have hpull := (hI.pull_idl hX hopen hlies hPc).1
    have hpow := (hI.ops hpull hpull).2.2.1 d₀
    have hmul := (hI.ops hpow hmc).1
    exact Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.isIdealSheaf_closure
      hB hV hMvar hmul C.space
  · rw [hres.eq_blowup]
    exact ((hd d₀ le_rfl).2).symm
  · intro R0 hR0 hcond
    have hb0 : (1 : K) ∈ Desingularization.WeakFactorization.chamberBoundaryIdeal F C R0 := by
      show (1 : K) ∈ R0 ∧ _
      refine ⟨R0.one_mem, fun A hA hs R hR hle => ?_⟩
      rw [map_one]
      show (1 : L) ∈ R ∧ _
      refine ⟨R.one_mem, 1, ?_⟩
      rw [pow_one]
      exact Submodule.subset_span (hcond A hA hs R hR hle)
    obtain ⟨R0', hR0', hdom0⟩ := below (Wd := Wd) hC hR0
    obtain ⟨N', hN'⟩ := hNC F Y I Wd
    obtain ⟨Ch, hCh, -⟩ := hN' R0' hR0'
    obtain ⟨Inv, -, -, hone, -⟩ := exists_chamberPoint (Wd := Wd) hCC hC hR0 hR0' hdom0 hCh
    have hP0 : (1 : K) ∈ Desingularization.WeakFactorization.idealProduct
        (Desingularization.WeakFactorization.weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) R0 :=
      hone hb0 _ (sum_puncturedInterval _)
    have hCI0 : (1 : K) ∈ chamberIdeal F C R0 := one_mem_spanIn_mul hb0 hP0
    show (1 : K) ∈ R0 ∧ _
    refine ⟨R0.one_mem, fun R' hR' hle => ?_⟩
    have hR'M := hR'
    obtain ⟨R, hR, j, hj, hj0, A, hA, hR'A, hdomR⟩ := hR'
    have hl := (hB.spec_iff.1 hR'A).1
    have hR0R : R0 ≤ R := le_of_dominates_localization hB hV hX hR0 hR hl hle hdomR
    have hPR : (1 : K) ∈ Desingularization.WeakFactorization.idealProduct
        (Desingularization.WeakFactorization.weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) R := by
      rw [hI.gen hX hPc hR0 hR hR0R]
      exact Submodule.subset_span hP0
    have hCIR : (1 : K) ∈ chamberIdeal F C R := by
      rw [hI.gen hX hCIc hR0 hR hR0R]
      exact Submodule.subset_span hCI0
    have hpullR' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback C.space
        (Desingularization.WeakFactorization.idealProduct
          (Desingularization.WeakFactorization.weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C))) R' :=
      Submodule.subset_span ⟨R, hR, hdomR, hPR⟩
    have hπ : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R' :=
      Submodule.subset_span ⟨R, hR, hdomR, hCIR⟩
    have hmR' : (1 : K) ∈ m R' :=
      one_mem_of_isMonoIdeal hI hMvar hmc hR'M (hres.monomial_ideal R' hR'M) hπ hV
    exact one_mem_spanIn_mul (one_mem_span_pow hpullR' d₀) hmR'

end Desingularization.WeakFactorization.ChamberResolution
