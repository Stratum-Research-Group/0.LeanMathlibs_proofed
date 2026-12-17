import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.Defs
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
open scoped Pointwise

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem le_normalization_of_self (B : Subalgebra k K) :
    B ≤ _root_.Desingularization.LogRegularModels.normalization B := by
  intro x hx
  rw [_root_.Desingularization.LogRegularModels.normalization.eq_1]
  exact Algebra.subset_adjoin (isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))

private theorem le_away_of_self (B : Subalgebra k K) (s : K) : B ≤ away B s := by
  intro x hx
  rw [away.eq_1]
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem le_normalizedBlowupChart_of_self (B : Subalgebra k K) (X : Set K) (s : K) :
    B ≤ normalizedBlowupChart B X s := by
  intro x hx
  rw [Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart.eq_1]
  exact le_normalization_of_self _ (Algebra.subset_adjoin (Or.inl hx))

theorem generatesOn_patchedIdeal {ι : Type} {C : ι → Subalgebra k K} {G : ι → Set K}
    (hglue : ∀ a a' R, R ∈ _root_.Desingularization.LogRegularModels.spec (C a) → R ∈ _root_.Desingularization.LogRegularModels.spec (C a') → _root_.Desingularization.LogRegularModels.spanIn R (G a) = _root_.Desingularization.LogRegularModels.spanIn R (G a'))
    {a : ι} (hG : G a ⊆ C a) : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (C a) (patchIdeal C G) (G a) := by
  refine ⟨hG, fun R hR => ?_⟩
  have h : ∃ b, R ∈ _root_.Desingularization.LogRegularModels.spec (C b) := ⟨a, hR⟩
  rw [patchIdeal.eq_1, dif_pos h]
  exact hglue _ _ R h.choose_spec hR

theorem isIdeal_patchedIdeal (hi : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {ι : Type} {C : ι → Subalgebra k K} {G : ι → Set K}
    (hglue : ∀ a a' R, R ∈ _root_.Desingularization.LogRegularModels.spec (C a) → R ∈ _root_.Desingularization.LogRegularModels.spec (C a') → _root_.Desingularization.LogRegularModels.spanIn R (G a) = _root_.Desingularization.LogRegularModels.spanIn R (G a'))
    (hG : ∀ a, G a ⊆ C a) (hC : ∀ a, Desingularization.LogRegularModels.IsAffineChart (C a)) (hne : ∀ a, ∃ f ∈ G a, f ≠ 0) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal (⋃ a, _root_.Desingularization.LogRegularModels.spec (C a)) (patchIdeal C G) := by
  refine hi.loc fun R hR => ?_
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hR
  exact ⟨C a, G a, hC a, ha, generatesOn_patchedIdeal hglue (hG a), hne a⟩

theorem isVariety_iUnion_spec (hb : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hv : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {ι : Type} [Nonempty ι]
    (C : ι → Subalgebra k K) (hC : ∀ a, Desingularization.LogRegularModels.IsAffineChart (C a)) (hsub : ∀ a, _root_.Desingularization.LogRegularModels.spec (C a) ⊆ W) :
    _root_.Desingularization.LogRegularModels.IsNormalVariety (⋃ a, _root_.Desingularization.LogRegularModels.spec (C a)) := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  refine hv.openVar K _ W hW ⟨Set.iUnion_subset hsub, fun R hR => ?_⟩ ⟨⊤, Set.mem_iUnion.mpr ⟨a₀, hb.top (hC a₀).2.1⟩⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hR
  exact ⟨C a, hC a, ha, Set.subset_iUnion (fun b => _root_.Desingularization.LogRegularModels.spec (C b)) a⟩

theorem spec_blowupChart_subset_blowup (hn : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {Sg : Set K} {s : K}
    (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hA : _root_.Desingularization.LogRegularModels.spec A ⊆ W) (hg : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A J Sg) (hs : s ∈ Sg) (hs0 : s ≠ 0) :
    _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A Sg s) ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup W J := by
  intro R hR
  exact ((hn.charts hW hA hg).mpr ⟨s, hs, hs0, hR⟩).1

theorem span_mul_congr {R : Subalgebra k K} {X Y X' Y' : Set K} (hX : _root_.Desingularization.LogRegularModels.spanIn R X = _root_.Desingularization.LogRegularModels.spanIn R X')
    (hY : _root_.Desingularization.LogRegularModels.spanIn R Y = _root_.Desingularization.LogRegularModels.spanIn R Y') : _root_.Desingularization.LogRegularModels.spanIn R (X * Y) = _root_.Desingularization.LogRegularModels.spanIn R (X' * Y') := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at *
  rw [← Submodule.span_mul_span, ← Submodule.span_mul_span, SetLike.coe_injective hX, SetLike.coe_injective hY]

theorem span_union_congr {R : Subalgebra k K} {X Y X' Y' : Set K} (hX : _root_.Desingularization.LogRegularModels.spanIn R X = _root_.Desingularization.LogRegularModels.spanIn R X')
    (hY : _root_.Desingularization.LogRegularModels.spanIn R Y = _root_.Desingularization.LogRegularModels.spanIn R Y') : _root_.Desingularization.LogRegularModels.spanIn R (X ∪ Y) = _root_.Desingularization.LogRegularModels.spanIn R (X' ∪ Y') := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at *
  rw [Submodule.span_union, Submodule.span_union, SetLike.coe_injective hX, SetLike.coe_injective hY]

end

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem algebraMap_mem_ambient (p : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    algebraMap _ S.AmbientFunctionField p ∈ S.baseAlgebra := by
  induction p using MvPolynomial.induction_on
  next c =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ c
  next p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  next p v hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [← JetSetup.ambientCoordinate.eq_1, JetSetup.baseAlgebra.eq_1]
    exact Algebra.subset_adjoin (Or.inl ⟨v, rfl⟩)

theorem parameter_ne_zero : S.tCoordinate ≠ 0 := by
  rw [JetSetup.tCoordinate.eq_1, JetSetup.ambientCoordinate.eq_1]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero _)

theorem ambient_fg : S.baseAlgebra.FG := by
  rw [JetSetup.baseAlgebra.eq_1]
  exact Subalgebra.fg_def.mpr ⟨_, (Set.finite_range _).union (S.baseIdealGenerators.finite_toSet.image _), rfl⟩

theorem fraction_field_ambient : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField S.baseAlgebra := by
  intro x
  obtain ⟨p, r, hr, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) x
  exact ⟨_, S.algebraMap_mem_ambient p, _, S.algebraMap_mem_ambient r,
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr, rfl⟩

theorem coordinate_mem_base (v) : S.ambientCoordinate v ∈ S.normalizedBaseAlgebra := by
  rw [JetSetup.normalizedBaseAlgebra.eq_1]
  refine le_normalization_of_self _ ?_
  rw [JetSetup.ambientCoordinate.eq_1]
  exact S.algebraMap_mem_ambient _

section
variable [Desingularization.PerfectBaseField k]

theorem isChart_base : Desingularization.LogRegularModels.IsAffineChart S.normalizedBaseAlgebra := by
  rw [JetSetup.normalizedBaseAlgebra.eq_1]
  exact ((ChartProperties.normalizationFinite k) S.ambient_fg S.fraction_field_ambient).1

end

namespace PatchAtlas

variable {S} {D : S.PatchAtlas} (hG : D.IsAdmissible)
include hG

namespace IsAdmissible

theorem parameter_mem_baseChart (a : Fin D.numPatches) : S.tCoordinate ∈ D.patchRing a := by
  rw [PatchAtlas.patchRing.eq_1, JetSetup.tCoordinate.eq_1]
  exact le_away_of_self _ _ (le_away_of_self _ _ (S.coordinate_mem_base _))

theorem baseChart_le_blowupChart (a : Fin D.numPatches) : D.patchRing a ≤ D.blowupChart a := by
  rw [PatchAtlas.blowupChart.eq_1]
  exact le_normalizedBlowupChart_of_self _ _ _

theorem parameter_mem_blowupChart (a : Fin D.numPatches) : S.tCoordinate ∈ D.blowupChart a := by
  exact hG.baseChart_le_blowupChart a (hG.parameter_mem_baseChart a)

theorem center_subset_baseChart (a : Fin D.numPatches) : D.centerSet a ⊆ D.patchRing a := by
  rw [PatchAtlas.centerSet.eq_1]
  rintro x (rfl | ⟨i, rfl⟩)
  · exact pow_mem (hG.parameter_mem_baseChart a) _
  · exact hG.centerGenerator_mem a i

theorem center_finite (a : Fin D.numPatches) : (D.centerSet a).Finite := by
  rw [PatchAtlas.centerSet.eq_1]
  exact (Set.finite_range _).insert _

theorem selected_ne_zero (a : Fin D.numPatches) (e) : D.mixedGenerator a e ≠ 0 := by
  rw [PatchAtlas.mixedGenerator.eq_1]
  rcases e with e | j
  · exact hG.weightedFittingGenerator_ne_zero a e
  · exact mul_ne_zero (pow_ne_zero _ S.parameter_ne_zero) (hG.fittingGenerator_ne_zero a j)

theorem selected_mem_right_factor (a : Fin D.numPatches) (e) : D.mixedGenerator a e ∈ D.mixedSet a := by
  rw [PatchAtlas.mixedGenerator.eq_1, PatchAtlas.mixedSet.eq_1, PatchAtlas.weightedFittingSet.eq_1,
    PatchAtlas.fittingSet.eq_1]
  rcases e with e | j
  · exact Or.inl ⟨e, rfl⟩
  · exact Or.inr (Set.mul_mem_mul (Set.mem_singleton _) ⟨j, rfl⟩)

theorem right_factor_subset_blowupChart (a : Fin D.numPatches) : D.mixedSet a ⊆ D.blowupChart a := by
  rw [PatchAtlas.mixedSet.eq_1, PatchAtlas.weightedFittingSet.eq_1, PatchAtlas.fittingSet.eq_1]
  rintro x (⟨e, rfl⟩ | ⟨y, hy, z, ⟨j, rfl⟩, rfl⟩)
  · exact hG.weightedFittingGenerator_mem a e
  · rw [Set.mem_singleton_iff.mp hy]
    exact mul_mem (pow_mem (hG.parameter_mem_blowupChart a) _) (hG.fittingGenerator_mem a j)

theorem product_center_subset_blowupChart (a : Fin D.numPatches) : D.productSet a ⊆ D.blowupChart a := by
  rw [PatchAtlas.productSet.eq_1]
  rintro x ⟨y, hy, z, hz, rfl⟩
  rw [PatchAtlas.fittingSet.eq_1] at hy
  obtain ⟨j, rfl⟩ := hy
  exact mul_mem (hG.fittingGenerator_mem a j) (hG.right_factor_subset_blowupChart a hz)

theorem product_center_finite (a : Fin D.numPatches) : (D.productSet a).Finite := by
  rw [PatchAtlas.productSet.eq_1, PatchAtlas.mixedSet.eq_1, PatchAtlas.weightedFittingSet.eq_1,
    PatchAtlas.fittingSet.eq_1]
  exact (Set.finite_range _).mul ((Set.finite_range _).union ((Set.finite_singleton _).mul (Set.finite_range _)))

theorem generator_product_mem_product_center (i : D.ChartIndex) : D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2 ∈ D.productSet i.1 := by
  rw [PatchAtlas.productSet.eq_1]
  refine Set.mul_mem_mul ?_ (hG.selected_mem_right_factor _ _)
  rw [PatchAtlas.fittingSet.eq_1]
  exact ⟨_, rfl⟩

theorem generator_product_ne_zero (i : D.ChartIndex) : D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2 ≠ 0 := by
  exact mul_ne_zero (hG.fittingGenerator_ne_zero _ _) (hG.selected_ne_zero _ _)

theorem unit_mem_chartRing (i : D.ChartIndex) : D.chartRatio i ∈ D.secondBlowupChart i := by
  have hf := hG.fittingGenerator_ne_zero i.1 i.2.1
  have hmem : D.fittingGenerator i.1 i.2.1 * (S.tCoordinate ^ S.M * D.fittingGenerator i.1 i.2.1) ∈
      D.productSet i.1 := by
    rw [PatchAtlas.productSet.eq_1]
    refine Set.mul_mem_mul ?_ ?_
    · rw [PatchAtlas.fittingSet.eq_1]
      exact ⟨_, rfl⟩
    · rw [PatchAtlas.mixedSet.eq_1, PatchAtlas.fittingSet.eq_1]
      exact Or.inr (Set.mul_mem_mul (Set.mem_singleton _) ⟨_, rfl⟩)
  have heq : D.chartRatio i = D.fittingGenerator i.1 i.2.1 * (S.tCoordinate ^ S.M * D.fittingGenerator i.1 i.2.1) /
      (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2) := by
    rw [PatchAtlas.chartRatio.eq_1, mul_div_mul_left _ _ hf]
  rw [heq, PatchAtlas.secondBlowupChart.eq_1, Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart.eq_1]
  exact le_normalization_of_self _ (Algebra.subset_adjoin (Or.inr ⟨_, hmem, rfl⟩))

theorem unit_ne_zero (i : D.ChartIndex) : D.chartRatio i ≠ 0 := by
  rw [PatchAtlas.chartRatio.eq_1]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ S.parameter_ne_zero) (hG.fittingGenerator_ne_zero _ _))
    (hG.selected_ne_zero _ _)

theorem product_center_span_agree (a a' : Fin D.numPatches) (R) (h : R ∈ _root_.Desingularization.LogRegularModels.spec (D.blowupChart a)) (h' : R ∈ _root_.Desingularization.LogRegularModels.spec (D.blowupChart a')) :
    _root_.Desingularization.LogRegularModels.spanIn R (D.productSet a) = _root_.Desingularization.LogRegularModels.spanIn R (D.productSet a') := by
  simp only [PatchAtlas.productSet.eq_1, PatchAtlas.mixedSet.eq_1]
  have hF := hG.fittingSet_glue a a' R h h'
  exact span_mul_congr hF (span_union_congr (hG.weightedFittingSet_glue a a' R h h') (span_mul_congr rfl hF))

theorem nonempty_patches : Nonempty (Fin D.numPatches) := by
  exact ⟨⟨0, hG.numPatches_pos⟩⟩

variable [Desingularization.PerfectBaseField k]

theorem isChart_baseChart (a : Fin D.numPatches) : Desingularization.LogRegularModels.IsAffineChart (D.patchRing a) ∧ _root_.Desingularization.LogRegularModels.spec (D.patchRing a) ⊆ _root_.Desingularization.LogRegularModels.spec S.normalizedBaseAlgebra := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨h1, h1s⟩ := hb.away_chart S.isChart_base (hG.firstDenominator_mem a) (hG.firstDenominator_ne_zero a)
  obtain ⟨h2, h2s⟩ := hb.away_chart h1 (hG.secondDenominator_mem a) (hG.secondDenominator_ne_zero a)
  rw [PatchAtlas.patchRing.eq_1]
  refine ⟨h2, fun R hR => ?_⟩
  rw [h2s] at hR
  have hR1 := hR.1
  rw [h1s] at hR1
  exact hR1.1

theorem isVariety_baseUnion : _root_.Desingularization.LogRegularModels.IsNormalVariety D.patchSpace := by
  rw [PatchAtlas.patchSpace.eq_1]
  haveI : Nonempty (Fin D.numPatches) := hG.nonempty_patches
  exact isVariety_iUnion_spec (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k)
    ((ChartProperties.normalVarietyProperties k).spec_var S.isChart_base) D.patchRing
    (fun a => (hG.isChart_baseChart a).1) (fun a => (hG.isChart_baseChart a).2)

theorem isIdeal_firstCenter : _root_.Desingularization.LogRegularModels.IsCoherentIdeal D.patchSpace (patchIdeal D.patchRing D.centerSet) := by
  rw [PatchAtlas.patchSpace.eq_1]
  refine isIdeal_patchedIdeal (ChartProperties.idealSheafAxioms k) hG.centerSet_glue hG.center_subset_baseChart
    (fun a => (hG.isChart_baseChart a).1) (fun a => ⟨_, ?_, pow_ne_zero S.innerBound S.parameter_ne_zero⟩)
  rw [PatchAtlas.centerSet.eq_1]
  exact Set.mem_insert _ _

theorem isChart_blowupChart (a : Fin D.numPatches) : Desingularization.LogRegularModels.IsAffineChart (D.blowupChart a) := by
  rw [PatchAtlas.blowupChart.eq_1]
  exact ((ChartProperties.normalizedBlowupChartDescription k).blc_chart (hG.isChart_baseChart a).1 (hG.center_finite a)).1

theorem spec_blowupChart_subset (a : Fin D.numPatches) : _root_.Desingularization.LogRegularModels.spec (D.blowupChart a) ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup D.patchSpace (patchIdeal D.patchRing D.centerSet) := by
  have hgen := generatesOn_patchedIdeal hG.centerSet_glue (hG.center_subset_baseChart a)
  rw [PatchAtlas.blowupChart.eq_1]
  refine spec_blowupChart_subset_blowup (ChartProperties.normalizedBlowupChartDescription k) hG.isVariety_baseUnion ?_
    hgen ?_ (pow_ne_zero _ S.parameter_ne_zero)
  · rw [PatchAtlas.patchSpace.eq_1]
    exact Set.subset_iUnion (fun b => _root_.Desingularization.LogRegularModels.spec (D.patchRing b)) a
  · rw [PatchAtlas.centerSet.eq_1]
    exact Set.mem_insert _ _

theorem isVariety_firstBlowup : _root_.Desingularization.LogRegularModels.IsNormalVariety D.blowupSpace := by
  have hW := (NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup
    (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k)
    (ChartProperties.idealSheafAxioms k) (ChartProperties.normalizationFinite k)
    (ChartProperties.normalizationInvariant k) (ChartProperties.gradingProperties k)
    hG.isVariety_baseUnion hG.isIdeal_firstCenter).1
  rw [PatchAtlas.blowupSpace.eq_1]
  haveI : Nonempty (Fin D.numPatches) := hG.nonempty_patches
  exact isVariety_iUnion_spec (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k)
    hW D.blowupChart hG.isChart_blowupChart hG.spec_blowupChart_subset

theorem isIdeal_secondCenter : _root_.Desingularization.LogRegularModels.IsCoherentIdeal D.blowupSpace (patchIdeal D.blowupChart D.productSet) := by
  rw [PatchAtlas.blowupSpace.eq_1]
  refine isIdeal_patchedIdeal (ChartProperties.idealSheafAxioms k) hG.product_center_span_agree
    hG.product_center_subset_blowupChart hG.isChart_blowupChart (fun a => ?_)
  have j : Fin (D.numFittingGenerators a) := ⟨0, hG.numFittingGenerators_pos a⟩
  exact ⟨_, hG.generator_product_mem_product_center (Sigma.mk a (j, Sum.inr j) : D.ChartIndex),
    hG.generator_product_ne_zero (Sigma.mk a (j, Sum.inr j) : D.ChartIndex)⟩

theorem isChart_chartRing (i : D.ChartIndex) : Desingularization.LogRegularModels.IsAffineChart (D.secondBlowupChart i) := by
  rw [PatchAtlas.secondBlowupChart.eq_1]
  exact ((ChartProperties.normalizedBlowupChartDescription k).blc_chart (hG.isChart_blowupChart i.1)
    (hG.product_center_finite i.1)).1

theorem spec_chartRing_subset (i : D.ChartIndex) : _root_.Desingularization.LogRegularModels.spec (D.secondBlowupChart i) ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup D.blowupSpace (patchIdeal D.blowupChart D.productSet) := by
  have hgen := generatesOn_patchedIdeal hG.product_center_span_agree (hG.product_center_subset_blowupChart i.1)
  rw [PatchAtlas.secondBlowupChart.eq_1]
  refine spec_blowupChart_subset_blowup (ChartProperties.normalizedBlowupChartDescription k) hG.isVariety_firstBlowup ?_
    hgen (hG.generator_product_mem_product_center i) (hG.generator_product_ne_zero i)
  rw [PatchAtlas.blowupSpace.eq_1]
  exact Set.subset_iUnion (fun b => _root_.Desingularization.LogRegularModels.spec (D.blowupChart b)) i.1

theorem isChart_affineChart (i : D.ChartIndex) :
    Desingularization.LogRegularModels.IsAffineChart (D.affineChart i) ∧ _root_.Desingularization.LogRegularModels.spec (D.affineChart i) = {R ∈ _root_.Desingularization.LogRegularModels.spec (D.secondBlowupChart i) | _root_.Desingularization.LogRegularModels.IsUnitIn R (D.chartRatio i)} := by
  rw [PatchAtlas.affineChart.eq_1]
  exact (ChartProperties.subalgebraSpectrumProperties k).away_chart (hG.isChart_chartRing i) (hG.unit_mem_chartRing i)
    (hG.unit_ne_zero i)

theorem totalSpace_subset : D.resolvedSpace ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup D.blowupSpace (patchIdeal D.blowupChart D.productSet) := by
  rw [PatchAtlas.resolvedSpace.eq_1]
  refine Set.iUnion_subset fun i R hR => ?_
  rw [(hG.isChart_affineChart i).2] at hR
  exact hG.spec_chartRing_subset i hR.1

theorem nonempty_charts : Nonempty D.ChartIndex := by
  have j : Fin (D.numFittingGenerators ⟨0, hG.numPatches_pos⟩) := ⟨0, hG.numFittingGenerators_pos _⟩
  exact ⟨(Sigma.mk ⟨0, hG.numPatches_pos⟩ (j, Sum.inr j) : D.ChartIndex)⟩

theorem isVariety_totalSpace : _root_.Desingularization.LogRegularModels.IsNormalVariety D.resolvedSpace ∧ _root_.Desingularization.LogRegularModels.IsOpenSubspace D.resolvedSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup D.blowupSpace (patchIdeal D.blowupChart D.productSet)) := by
  have hW := (NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup
    (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k)
    (ChartProperties.idealSheafAxioms k) (ChartProperties.normalizationFinite k)
    (ChartProperties.normalizationInvariant k) (ChartProperties.gradingProperties k)
    hG.isVariety_firstBlowup hG.isIdeal_secondCenter).1
  have hsub : ∀ i, _root_.Desingularization.LogRegularModels.spec (D.affineChart i) ⊆
      _root_.Desingularization.LogRegularModels.normalizedBlowup D.blowupSpace (patchIdeal D.blowupChart D.productSet) :=
    fun i => (Set.subset_iUnion (fun j => _root_.Desingularization.LogRegularModels.spec (D.affineChart j)) i).trans
      (by rw [← PatchAtlas.resolvedSpace.eq_1]; exact hG.totalSpace_subset)
  haveI : Nonempty D.ChartIndex := hG.nonempty_charts
  refine ⟨?_, hG.totalSpace_subset, fun R hR => ?_⟩
  · rw [PatchAtlas.resolvedSpace.eq_1]
    exact isVariety_iUnion_spec (ChartProperties.subalgebraSpectrumProperties k)
      (ChartProperties.normalVarietyProperties k) hW D.affineChart (fun i => (hG.isChart_affineChart i).1) hsub
  · rw [PatchAtlas.resolvedSpace.eq_1] at hR
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hR
    refine ⟨_, (hG.isChart_affineChart i).1, hi, ?_⟩
    rw [PatchAtlas.resolvedSpace.eq_1]
    exact Set.subset_iUnion (fun j => _root_.Desingularization.LogRegularModels.spec (D.affineChart j)) i

end IsAdmissible

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
