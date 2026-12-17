import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalization
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement

namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace NormalizedBlowupEqNormalizationBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isIntegral_of_isIntegral_normalize {A : Subalgebra k K} {x : K} (hx : IsIntegral (_root_.Desingularization.LogRegularModels.normalization A) x) : IsIntegral A x := by
  let _ : Algebra A (_root_.Desingularization.LogRegularModels.normalization A) := (Subalgebra.inclusion (_root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize A)).toRingHom.toAlgebra
  have : IsScalarTower A (_root_.Desingularization.LogRegularModels.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A (_root_.Desingularization.LogRegularModels.normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := K)).1 (mem_normalization_iff.1 y.2)⟩
  exact isIntegral_trans x hx

theorem mem_of_isIntegral_of_mem_spec_normalize {A R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization A)) {x : K} (hx : IsIntegral R x) :
    x ∈ R := by
  obtain ⟨m, -, hu, h⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.exists_mul_isIntegral_of_mem_spec hR hx
  have hm : m * x ∈ R := BirationalAlgebra.Localizations.le_of_mem_spec hR (mem_normalization_iff.2 (isIntegral_of_isIntegral_normalize h))
  rw [← inv_mul_cancel_left₀ hu.2.1 x]
  exact mul_mem hu.2.2 hm

end NormalizedBlowupEqNormalizationBlowup

open NormalizedBlowupEqNormalizationBlowup in
theorem normalizedBlowup_eq_normalizationBlowup (k : Type u) [Field k] : NormalizedBlowupEqNormalizationBlowup k := by
  intro K _ _ W J _ _
  ext R'
  constructor
  · rintro ⟨R, hRW, j, hj, j0, N, rfl, hR'N, hdom⟩
    set B := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R) with hB
    have hL : BirationalAlgebra.IsLocalSubalgebra R' := (BirationalAlgebra.Localizations.mem_spec_iff.1 hR'N).1
    have hBR' : B ≤ R' := (_root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize B).trans (BirationalAlgebra.Localizations.le_of_mem_spec hR'N)
    obtain ⟨R'', ⟨hR''B, hdom'⟩, -⟩ := BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hL hBR'
    have hRB : R ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hB'' : B ≤ R'' := BirationalAlgebra.Localizations.le_of_mem_spec hR''B
    refine ⟨R'', ⟨R, hRW, j, hj, j0, hR''B, ?_⟩, ?_, hdom'⟩
    · exact ⟨hRB.trans hB'', fun f hf =>
        ⟨hB'' (hRB hf.1), fun hu => (hdom.2 hf).2 (BirationalAlgebra.Localizations.IsUnitIn.mono hdom'.1 hu)⟩⟩
    · refine BirationalAlgebra.Localizations.mem_spec_iff.2 ⟨hL, fun x hx => _root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.mem_of_isIntegral_of_mem_spec_normalize hR'N (_root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.isIntegral_of_le hdom'.1 (mem_normalization_iff.1 hx)),
        fun x hx => ?_⟩
      obtain ⟨a, ha, b, hb, hu, rfl⟩ := (BirationalAlgebra.Localizations.mem_spec_iff.1 hR'N).2.2 x hx
      exact ⟨a, _root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.normalize_mono hB'' ha, b, _root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.normalize_mono hB'' hb, hu, rfl⟩
  · rintro ⟨R'', ⟨R, hRW, j, hj, j0, hR''B, hd1⟩, hR', hd2⟩
    refine ⟨R, hRW, j, hj, j0, _, rfl, ?_, BirationalAlgebra.Localizations.dominates_trans hd2 hd1⟩
    have hBR'' := BirationalAlgebra.Localizations.le_of_mem_spec hR''B
    obtain ⟨hL, hle, hloc⟩ := BirationalAlgebra.Localizations.mem_spec_iff.1 hR'
    refine BirationalAlgebra.Localizations.mem_spec_iff.2 ⟨hL, (_root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.normalize_mono hBR'').trans hle, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
    obtain ⟨s, hs, su, hsa⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.exists_mul_isIntegral_of_mem_spec hR''B (mem_normalization_iff.1 ha)
    obtain ⟨t, ht, tu, htb⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.exists_mul_isIntegral_of_mem_spec hR''B (mem_normalization_iff.1 hb)
    refine ⟨s * a * t, mul_mem (mem_normalization_iff.2 hsa) (_root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize _ ht),
      t * b * s, mul_mem (mem_normalization_iff.2 htb) (_root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize _ hs), ?_, ?_⟩
    · exact BirationalAlgebra.Localizations.IsUnitIn.mul (BirationalAlgebra.Localizations.IsUnitIn.mul (BirationalAlgebra.Localizations.IsUnitIn.mono hd2.1 tu) hu) (BirationalAlgebra.Localizations.IsUnitIn.mono hd2.1 su)
    · rw [show s * a * t = a * (s * t) by ring, show t * b * s = b * (s * t) by ring,
        mul_div_mul_right _ _ (mul_ne_zero su.2.1 tu.2.1)]

end Desingularization.SemistableReduction.SchemeModels

