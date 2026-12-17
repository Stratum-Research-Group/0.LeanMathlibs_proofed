import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartInclusions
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

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

variable (D : S.PatchAtlas)

def CoordTPowerInSpans : Prop :=
  ∀ a, ∃ N : ℕ, S.tCoordinate ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.fittingSet a) ∧ S.tCoordinate ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.weightedFittingSet a)

def ExistsPatchInvertingCoordT : Prop :=
  ∃ a, (D.firstDenominator a)⁻¹ ∈ S.coordAlgebraAway ∧ (D.secondDenominator a)⁻¹ ∈ S.coordAlgebraAway ∧ S.tCoordinate⁻¹ ∈ D.patchRing a

theorem mul_self_mem_span_productSet {B : Subalgebra k S.AmbientFunctionField} (a : Fin D.numPatches) {t : S.AmbientFunctionField} (hj : t ∈ _root_.Desingularization.LogRegularModels.spanIn B (D.fittingSet a))
    (hn : t ∈ _root_.Desingularization.LogRegularModels.spanIn B (D.weightedFittingSet a)) : t * t ∈ _root_.Desingularization.LogRegularModels.spanIn B (D.productSet a) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at *
  rw [SetLike.mem_coe] at *
  have h := Submodule.mul_mem_mul hj hn
  rw [Submodule.span_mul_span] at h
  exact Submodule.span_mono (Set.mul_subset_mul_left Set.subset_union_left) h

variable {D} (hG : D.IsAdmissible)
include hG

namespace IsAdmissible

theorem mem_spec_coordAlgebraAway (hT : D.CoordTPowerInSpans) (R : Subalgebra k S.AmbientFunctionField) (hR : R ∈ D.resolvedSpace) (hTi : S.tCoordinate⁻¹ ∈ R) :
    R ∈ _root_.Desingularization.LogRegularModels.spec S.coordAlgebraAway := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hR
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hAR : D.affineChart i ≤ R := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hi
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := (hb.spec_iff.1 hi).1
  have hBR : S.coordAlgebraAway ≤ R := Algebra.adjoin_le (Set.union_subset
    (by rintro _ ⟨v, rfl⟩; exact hAR (D.coord_mem_chart i v)) (Set.singleton_subset_iff.2 hTi))
  obtain ⟨R₀, ⟨hR₀, hd⟩, -⟩ := hb.centre hloc hBR
  have hN₀ : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R₀ := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec S.coordAlgebraAway_normal hR₀
  have hB₀ : S.coordAlgebraAway ≤ R₀ := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hR₀
  have inv : ∀ x, x ∈ R₀ → x ≠ 0 → x⁻¹ ∈ R → x⁻¹ ∈ R₀ := fun x hx hx0 hxi =>
    (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isUnit_of_dominates hd hx ⟨hd.1 hx, hx0, hxi⟩).2.2
  have hc' : (D.firstDenominator i.1)⁻¹ ∈ R₀ := inv _ (hG.coordSubring_le hN₀ hB₀ (hG.firstDenominator_mem i.1)) (hG.firstDenominator_ne_zero _)
    (hAR (D.initialChart_le_chart i (D.inv_h_mem_initialChart i.1)))
  have hbc0 : D.secondDenominator i.1 ∈ R₀ := Algebra.adjoin_le (Set.union_subset (hG.coordSubring_le hN₀ hB₀)
    (Set.singleton_subset_iff.2 hc')) (hG.secondDenominator_mem i.1)
  have hbc' : (D.secondDenominator i.1)⁻¹ ∈ R₀ := inv _ hbc0 (hG.secondDenominator_ne_zero _) (hAR (D.initialChart_le_chart i (D.inv_b_mem_initialChart i.1)))
  have hg0 : D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2 ∈ R₀ := hG.centerChart_le hN₀ hB₀ i.1 ⟨hc', hbc'⟩
    (mul_mem (hG.fittingGenerator_mem _ _) (hG.selectedNumerator_mem_centerChart _ _))
  have hgne : D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2 ≠ 0 := mul_ne_zero (hG.fittingGenerator_ne_zero _ _) (hG.selectedNumerator_ne_zero _ _)
  obtain ⟨N, hj, hn⟩ := hT i.1
  have hD0R : D.blowupChart i.1 ≤ R := (D.centerChart_le_blowupChart i).trans ((D.blowupChart_le_chart i).trans hAR)
  have h1 : S.tCoordinate ^ N * S.tCoordinate ^ N * (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)⁻¹ ∈ R :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.mul_mem_of_mem_spanIn hD0R (fun x hx => by
      rw [← div_eq_mul_inv]; exact hAR (D.blowupChart_le_chart i (D.div_mem_blowupChart i hx))) (D.mul_self_mem_span_productSet i.1 hj hn)
  have hgi : (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)⁻¹ ∈ R := by
    have hT0 := S.coordT_ne_zero
    rw [show (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)⁻¹ = (S.tCoordinate⁻¹ * S.tCoordinate) ^ N * (S.tCoordinate⁻¹ * S.tCoordinate) ^ N *
      (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)⁻¹ by rw [inv_mul_cancel₀ hT0, one_pow, one_mul, one_mul]]
    rw [show (S.tCoordinate⁻¹ * S.tCoordinate) ^ N * (S.tCoordinate⁻¹ * S.tCoordinate) ^ N * (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)⁻¹ =
      S.tCoordinate⁻¹ ^ N * S.tCoordinate⁻¹ ^ N * (S.tCoordinate ^ N * S.tCoordinate ^ N * (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)⁻¹) by ring]
    exact mul_mem (mul_mem (pow_mem hTi _) (pow_mem hTi _)) h1
  have hA := hG.chart_le hN₀ hB₀ i ⟨hc', hbc'⟩ (inv _ hg0 hgne hgi)
  rw [Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.eq_of_mem_spec_of_dominates hb hi hA hd]
  exact hR₀

theorem mem_chartSpace (hT : D.CoordTPowerInSpans) (hP : D.ExistsPatchInvertingCoordT) (R : Subalgebra k S.AmbientFunctionField) (hR : R ∈ _root_.Desingularization.LogRegularModels.spec S.coordAlgebraAway) : R ∈ D.resolvedSpace := by
  obtain ⟨a, hca, hba, hTa⟩ := hP
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := (hb.spec_iff.1 hR).1
  have hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec S.coordAlgebraAway_normal hR
  have hB : S.coordAlgebraAway ≤ R := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hR
  have hh : (D.firstDenominator a)⁻¹ ∈ R ∧ (D.secondDenominator a)⁻¹ ∈ R := ⟨hB hca, hB hba⟩
  have hD := hG.centerChart_le hN hB a hh
  have hTi : S.tCoordinate⁻¹ ∈ R := hB S.inv_coordT_mem_coordAlgebraAway
  obtain ⟨N, hj, hn⟩ := hT a
  have hTU : _root_.Desingularization.LogRegularModels.IsUnitIn R (S.tCoordinate ^ N) :=
    ⟨hB (pow_mem (S.coordAlgebra_le_coordAlgebraAway S.coordT_mem_coordAlgebra) _), pow_ne_zero _ S.coordT_ne_zero, by rw [← inv_pow]; exact pow_mem hTi _⟩
  have pick : ∀ {ι : Type} (f : ι → S.AmbientFunctionField), (∀ j, f j ∈ R) →
      S.tCoordinate ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (Set.range f) → ∃ j, _root_.Desingularization.LogRegularModels.IsUnitIn R (f j) := by
    intro ι f hf hs
    by_contra hc
    simp only [not_exists] at hc
    have hsub : Set.range f ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := by rintro _ ⟨j, rfl⟩; exact ⟨hf j, hc j⟩
    have h2 : S.tCoordinate ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.nonUnits R) := Submodule.span_mono hsub (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spanIn_mono hD hs)
    rw [hb.nonU_add hloc] at h2
    exact h2.2 hTU
  obtain ⟨j, hjU⟩ := pick (D.fittingGenerator a) (fun j => hD (hG.fittingGenerator_mem a j)) hj
  obtain ⟨e, heU⟩ := pick (D.weightedFittingGenerator a) (fun e => hD (hG.weightedFittingGenerator_mem a e)) hn
  have hg : (D.fittingGenerator a j * D.mixedGenerator a (Sum.inl e))⁻¹ ∈ R := by
    show (D.fittingGenerator a j * D.weightedFittingGenerator a e)⁻¹ ∈ R
    rw [mul_inv]; exact mul_mem hjU.2.2 heU.2.2
  have hA := hG.chart_le hN hB ⟨a, j, Sum.inl e⟩ hh hg
  have hBA : S.coordAlgebraAway ≤ D.affineChart ⟨a, j, Sum.inl e⟩ := Algebra.adjoin_le (Set.union_subset
    (by rintro _ ⟨v, rfl⟩; exact D.coord_mem_chart _ v)
    (Set.singleton_subset_iff.2 (D.initialChart_le_chart ⟨a, j, Sum.inl e⟩ hTa)))
  exact Set.mem_iUnion.2 ⟨⟨a, j, Sum.inl e⟩, hb.mid hR hBA hA⟩

theorem chart_properties (hT : D.CoordTPowerInSpans) (hP : D.ExistsPatchInvertingCoordT) :
    (∀ i v, S.ambientCoordinate v ∈ D.affineChart i) ∧
    (∀ R ∈ D.resolvedSpace, (S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹ ∈ R → ∃ (B : Subalgebra k S.AmbientFunctionField), B = Algebra.adjoin k
        (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹}) ∧ R ∈ Desingularization.LogRegularModels.spec B) ∧
    ∀ R : Subalgebra k S.AmbientFunctionField, (∃ (B : Subalgebra k S.AmbientFunctionField), B = Algebra.adjoin k
        (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹}) ∧ R ∈ Desingularization.LogRegularModels.spec B) → R ∈ D.resolvedSpace :=
  ⟨D.coord_mem_chart, fun R hR hTi => ⟨S.coordAlgebraAway, rfl, hG.mem_spec_coordAlgebraAway hT R hR hTi⟩,
    fun R ⟨B, hB, hR⟩ => by subst hB; exact hG.mem_chartSpace hT hP R hR⟩

end IsAdmissible

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
