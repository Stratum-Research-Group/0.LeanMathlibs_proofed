import Desingularization.WeakFactorization.Domination.WeightedModelDomination
import Desingularization.WeakFactorization.WeightedModels.GeneratorsAndToricPoints
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.WeightedModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses

universe u

namespace Domination
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private lemma isUnitIn_iff' {R : Subalgebra k K} {x : K} :
    _root_.Desingularization.LogRegularModels.IsUnitIn R x ↔ x ∈ R ∧ x ≠ 0 ∧ x⁻¹ ∈ R := Iff.rfl

private lemma mem_nonUnits_iff' {R : Subalgebra k K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x := Iff.rfl

private lemma dominates_iff' {R' R : Subalgebra k K} :
    _root_.Desingularization.LogRegularModels.Dominates R' R ↔ R ≤ R' ∧ _root_.Desingularization.LogRegularModels.nonUnits R ⊆ _root_.Desingularization.LogRegularModels.nonUnits R' := Iff.rfl

private lemma le_normalization_self (B : Subalgebra k K) : B ≤ _root_.Desingularization.LogRegularModels.normalization B := fun y hy =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (A := K) (x := ⟨y, hy⟩))

private lemma isIntegral_of_le' {B R : Subalgebra k K} (h : B ≤ R) {x : K} (hx : IsIntegral B x) :
    IsIntegral R x := by
  letI : Algebra B R := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower B R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

private lemma isNormal_normalization' (A : Subalgebra k K) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (_root_.Desingularization.LogRegularModels.normalization A) := by
  have key : ∀ y ∈ _root_.Desingularization.LogRegularModels.normalization A, IsIntegral A y := by
    intro y hy
    have hle : _root_.Desingularization.LogRegularModels.normalization A ≤ (integralClosure A K).restrictScalars k :=
      Algebra.adjoin_le (fun z hz => hz)
    exact hle hy
  intro x hx
  letI : Algebra A (_root_.Desingularization.LogRegularModels.normalization A) :=
    (Subalgebra.inclusion (le_normalization_self A)).toRingHom.toAlgebra
  haveI : IsScalarTower A (_root_.Desingularization.LogRegularModels.normalization A) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral A (_root_.Desingularization.LogRegularModels.normalization A) := ⟨fun y =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A (_root_.Desingularization.LogRegularModels.normalization A) K)
      Subtype.val_injective).mp (key y y.2)⟩
  exact Algebra.subset_adjoin (isIntegral_trans (R := A) x hx)

theorem exists_normalized_blowup_dominated {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R0 : Subalgebra k K} (hR0 : R0 ∈ W) (hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (hRnorm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) {g : K} (hg0 : g ≠ 0)
    (hg : _root_.Desingularization.LogRegularModels.spanIn R (J R0) = _root_.Desingularization.LogRegularModels.spanIn R {g}) : ∃ Rt ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J, _root_.Desingularization.LogRegularModels.Dominates R Rt := by
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨t, ht, ht0, hT⟩ := exists_generator_of_span_eq_singleton hRloc hg0 hg
  have hquot : ∀ f ∈ J R0, f / t ∈ R := by
    intro f hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hT hf)
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    exact a.2
  have hd' := dominates_iff'.mp hd
  have hBR : Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / t) '' J R0) ≤ R :=
    Algebra.adjoin_le (Set.union_subset hd'.1 (by rintro _ ⟨f, hf, rfl⟩; exact hquot f hf))
  have hAR : _root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / t) '' J R0)) ≤ R :=
    Algebra.adjoin_le (fun x hx => hRnorm x (isIntegral_of_le' hBR hx))
  obtain ⟨Rt, ⟨hRt, hdomt⟩, -⟩ := hSP.centre hRloc hAR
  have hdomt' := dominates_iff'.mp hdomt
  refine ⟨Rt, ?_, hdomt⟩
  have hR0Rt : R0 ≤ Rt := fun x hx =>
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRt (le_normalization_self _ (Algebra.subset_adjoin (Or.inl hx)))
  unfold _root_.Desingularization.LogRegularModels.normalizedBlowup
  refine ⟨R0, hR0, t, ht, ht0, _, rfl, hRt, dominates_iff'.mpr ⟨hR0Rt, ?_⟩⟩
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_nonUnits_iff'.mp hx
  obtain ⟨-, hx3⟩ := mem_nonUnits_iff'.mp (hd'.2 hx)
  refine mem_nonUnits_iff'.mpr ⟨hR0Rt hx1, fun hu => hx3 ?_⟩
  obtain ⟨-, hx0, hxi⟩ := isUnitIn_iff'.mp hu
  exact isUnitIn_iff'.mpr ⟨hd'.1 hx1, hx0, hdomt'.1 hxi⟩

private lemma mem_idealProduct_of' {J : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {s : Finset ℤ} {R0 : Subalgebra k K}
    {g : ℤ → K} (hg : ∀ l ∈ s, g l ∈ J l R0) : (∏ l ∈ s, g l) ∈ idealProduct J s R0 :=
  Submodule.subset_span ⟨g, hg, rfl⟩

private lemma exists_unit_product {R R0 : Subalgebra k K} (hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (hR0R : R0 ≤ R) (J : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (s : Finset ℤ) {j : K} (hj0 : j ≠ 0)
    (hj : j ∈ idealProduct J s R0) (hquot : ∀ f ∈ idealProduct J s R0, f / j ∈ R) :
    ∃ g : ℤ → K, (∀ l ∈ s, g l ∈ J l R0) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R ((∏ l ∈ s, g l) / j) := by
  by_contra hne
  push Not at hne
  have hadd := (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).nonU_add hRloc
  have key : ∀ x ∈ idealProduct J s R0, x / j ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    intro x hx
    have hx' : x ∈ Submodule.span R0 {f | ∃ g : ℤ → K, (∀ l ∈ s, g l ∈ J l R0) ∧ f = ∏ l ∈ s, g l} := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      exact mem_nonUnits_iff'.mpr ⟨hquot _ (mem_idealProduct_of' hg), hne g hg⟩
    | zero =>
      rw [zero_div]
      exact mem_nonUnits_iff'.mpr ⟨R.zero_mem, fun h => (isUnitIn_iff'.mp h).2.1 rfl⟩
    | add y z _ _ hy hz =>
      have h' : y / j + z / j ∈ Submodule.span R (_root_.Desingularization.LogRegularModels.nonUnits R) :=
        Submodule.add_mem _ (Submodule.subset_span hy) (Submodule.subset_span hz)
      rw [add_div, ← hadd]
      exact h'
    | smul a y _ hy =>
      have h' : (⟨(a : K), hR0R a.2⟩ : R) • (y / j) ∈ Submodule.span R (_root_.Desingularization.LogRegularModels.nonUnits R) :=
        Submodule.smul_mem _ _ (Submodule.subset_span hy)
      have heq : a • y / j = (⟨(a : K), hR0R a.2⟩ : R) • (y / j) := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_div_assoc]
      rw [← hadd, heq]
      exact h'
  have h1 := key j hj
  rw [div_self hj0] at h1
  exact (mem_nonUnits_iff'.mp h1).2 (isUnitIn_iff'.mpr ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩)

private lemma span_eq_of_unit_product {R R0 : Subalgebra k K} (J : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (s : Finset ℤ) {j : K} (hj0 : j ≠ 0) (hquot : ∀ f ∈ idealProduct J s R0, f / j ∈ R)
    {g : ℤ → K} (hg : ∀ l ∈ s, g l ∈ J l R0) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R ((∏ l ∈ s, g l) / j))
    {l : ℤ} (hl : l ∈ s) :
    g l ≠ 0 ∧ _root_.Desingularization.LogRegularModels.spanIn R (J l R0) = _root_.Desingularization.LogRegularModels.spanIn R {g l} := by
  obtain ⟨-, hu0, hu2⟩ := isUnitIn_iff'.mp hu
  have hP0 : ∏ i ∈ s, g i ≠ 0 := fun h => hu0 (by rw [h, zero_div])
  have hgl : g l ≠ 0 := fun h => hP0 (Finset.prod_eq_zero hl h)
  have hQ : g l * ∏ i ∈ s.erase l, g i = ∏ i ∈ s, g i := Finset.mul_prod_erase s g hl
  have hQ0 : ∏ i ∈ s.erase l, g i ≠ 0 := fun h => hP0 (by rw [← hQ, h, mul_zero])
  have hdiv : ∀ x ∈ J l R0, x / g l ∈ R := by
    intro x hx
    have hmem : (∏ i ∈ s, Function.update g l x i) ∈ idealProduct J s R0 := by
      refine mem_idealProduct_of' (fun i hi => ?_)
      by_cases h : i = l
      · subst h
        simpa using hx
      · rw [Function.update_of_ne h]
        exact hg i hi
    have h1 := hquot _ hmem
    have hprod : ∏ i ∈ s, Function.update g l x i = x * ∏ i ∈ s.erase l, g i := by
      rw [← Finset.mul_prod_erase s _ hl, Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have heq : x / g l = ((∏ i ∈ s, Function.update g l x i) / j) * ((∏ i ∈ s, g i) / j)⁻¹ := by
      rw [hprod, ← hQ]
      field_simp
    rw [heq]
    exact R.mul_mem h1 hu2
  refine ⟨hgl, ?_⟩
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.coe_set_eq]
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact Submodule.mem_span_singleton.mpr ⟨⟨x / g l, hdiv x hx⟩, by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact div_mul_cancel₀ x hgl⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (hg l hl))

theorem principal_of_mem_normalized_blowup {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R0 : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R0} J) :
    ∃ j, j ≠ 0 ∧ _root_.Desingularization.LogRegularModels.spanIn R (J R0) = _root_.Desingularization.LogRegularModels.spanIn R {j} ∧ R ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R0 : Set K) ∪
      (fun f => f / j) '' J R0))) := by
  unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at hR
  obtain ⟨R1, hR1, j, hj, hj0, A, rfl, hRA, -⟩ := hR
  rw [Set.mem_singleton_iff] at hR1
  subst hR1
  refine ⟨j, hj0, ?_, hRA⟩
  have hAR := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA
  have hquot : ∀ f ∈ J R1, f / j ∈ R := fun f hf =>
    hAR (le_normalization_self _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [SetLike.coe_set_eq]
  apply le_antisymm
  · rw [Submodule.span_le]
    intro f hf
    exact Submodule.mem_span_singleton.mpr ⟨⟨f / j, hquot f hf⟩, by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact div_mul_cancel₀ f hj0⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.mpr hj)

end Domination

open Domination in
theorem weightedModel_dominates_both_chambers : WeightedModelDominatesChambers.{u} := by
  unfold WeightedModelDominatesChambers
  intro k K L _ _ _ _ _ _ F Y I Wd N' hN R hR
  have hR' := hR
  unfold weightedModel _root_.Desingularization.LogRegularModels.normalizedBlowup at hR'
  obtain ⟨R0, hR0, j, hj, hj0, A, rfl, hRA, hdom⟩ := hR'
  have hd' := dominates_iff'.mp hdom
  have hAR := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hRA
  have hRloc := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isLocalSubalgebra_of_mem_spec (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hRA
  have hRnorm := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec (isNormal_normalization' _) hRA
  have hquot : ∀ f ∈ idealProduct (weightIdeal F Wd.charts) (weightRange N') R0, f / j ∈ R := fun f hf =>
    hAR (le_normalization_self _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  obtain ⟨g, hg, hu⟩ := exists_unit_product hRloc hd'.1 _ _ hj0 hj hquot
  have side : ∀ l ∈ weightRange N', ∃ Rt ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Wd.space (weightIdeal F Wd.charts l),
      _root_.Desingularization.LogRegularModels.Dominates R Rt := by
    intro l hl
    obtain ⟨hgl, hspan⟩ := span_eq_of_unit_product _ _ hj0 hquot hg hu hl
    exact exists_normalized_blowup_dominated hR0 hRloc hRnorm hdom hgl hspan
  have hpos := Wd.weightBound_pos
  refine ⟨?_, ?_⟩
  · rw [Wd.plus_space]
    exact side _ (by unfold weightRange; simp only [Finset.mem_erase, Finset.mem_Icc]; omega)
  · rw [Wd.minus_space]
    exact side _ (by unfold weightRange; simp only [Finset.mem_erase, Finset.mem_Icc]; omega)

end Desingularization.WeakFactorization
