import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ImageChart
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonvanishingIdeal
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChart
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K ResField : Type u} [Field K] [Algebra g.Eb K] [Field ResField] [Algebra g.Eb ResField]
  {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField} {ξ : Subalgebra g.vE.integer K} {ρ : ξ →ₐ[g.vE.integer] ResField} {ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField}
  {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {𝒳 : Desingularization.LogRegularModels.Model kk L.formField}

theorem normalizedClosureProperties : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties kk :=
  Desingularization.SemistableReduction.SingularLocusIdeals.normalizedClosureProperties_of_perfectBaseField (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite kk)

namespace ChartData
variable (d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ChartData L ξ X 𝒳)

theorem isAffineChart_normalizedImageModelChart (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X 𝒳) : Desingularization.LogRegularModels.IsAffineChart (d.normalizedImageModelChart ρs) :=
  ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.normalizedClosureProperties 𝒳 (L.comapSubalgebra ξ) ρs H.h𝒳 H.hξs H.hρs).2.2.2.1 d.O' d.hO' d.hO'X d.modelChart_le_comapSubalgebra).2.1

theorem mem_spec_normalizedImageModelChart_iff (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X 𝒳) (S' : Subalgebra kk LT.formField) :
    S' ∈ Desingularization.LogRegularModels.spec (d.normalizedImageModelChart ρs) ↔ S' ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace 𝒳 ρs ∧ ∃ S ∈ Desingularization.LogRegularModels.spec d.O', Desingularization.SemistableReduction.SingularLocusIdeals.LiesOverPoint 𝒳 ρs S' S :=
  ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.normalizedClosureProperties 𝒳 (L.comapSubalgebra ξ) ρs H.h𝒳 H.hξs H.hρs).2.2.2.1 d.O' d.hO' d.hO'X d.modelChart_le_comapSubalgebra).2.2.1 S'

theorem imageModelChart_le_normalizedImageModelChart : d.imageModelChart ρs ≤ d.normalizedImageModelChart ρs := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.le_normalization (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) _

theorem isLocalizationAtUnits_normalizedImageChart (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X 𝒳) : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits LT (LT.comapSubalgebra (d.normalizedImageChart ρ)) (d.normalizedImageModelChart ρs) := by
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hB := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g
  have hch := d.isAffineChart_normalizedImageModelChart H
  obtain ⟨-, hClev, -⟩ := d.fg_isChartDefinedOver_isLocalizationAtUnits_imageChart H.mat H.tie
  obtain ⟨-, -, hmod⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_fg_isChartDefinedOver_of_fg hch.1 (fun y hy => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator.mono d.imageModelChart_le_normalizedImageModelChart (d.isFractionWithUnitDenominator_imageModelChart H.mat H.tie y hy))
  have hup : LT.baseChangeSubalgebra (d.normalizedImageModelChart ρs) ≤ d.normalizedImageChart ρ := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le LT fun b hb => ?_
    have hi : IsIntegral (d.imageModelChart ρs) b := (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mem_normalization hB0).1 hb
    refine (Desingularization.SemistableReduction.LevelSubrings.ResidueImage.mem_normalization hB).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_embedding_of_forall_embedding_mem LT (fun b' hb' => ?_) hi)
    rw [d.imageChart_eq_baseChangeSubalgebra H.tie]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra LT hb'
  have hCup : d.imageChart ρ ≤ LT.baseChangeSubalgebra (d.normalizedImageModelChart ρs) := by
    rw [d.imageChart_eq_baseChangeSubalgebra H.tie]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_mono LT d.imageModelChart_le_normalizedImageModelChart
  have hEq : LT.comapSubalgebra (d.normalizedImageChart ρ) = LT.comapSubalgebra (LT.baseChangeSubalgebra (d.normalizedImageModelChart ρs)) := by
    apply le_antisymm
    · intro x hx
      have hi : IsIntegral (LT.comapSubalgebra (d.imageChart ρ)) x := (Desingularization.SemistableReduction.LevelSubrings.normalizationFormEqIntegralClosure kk g ResField LT (d.imageChart ρ) hClev (d.isChartDefinedOver_normalizedImageChart H) x).1 hx
      have hi' : IsIntegral (LT.comapSubalgebra (LT.baseChangeSubalgebra (d.normalizedImageModelChart ρs))) x := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_of_le (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mono LT hCup) hi
      refine hB0.mem_local.2 fun S hS => ?_
      obtain ⟨q, hq, rfl⟩ := id hS
      exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec hch.2.2 (hmod.localizationAt_mem_spec hq) x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isIntegral_of_le (hB0.spec_iff.1 hS).2.1 hi')
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mono LT hup
  rw [hEq]; exact hmod
end ChartData

theorem isUnitIn_aeval_formUniformizer (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {S : Subalgebra kk L.formField} (hO : L.subfieldIntegers ⊆ (S : Set L.formField)) (hU : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer)
    {f : Polynomial kk} (hf : f ≠ 0) : Desingularization.LogRegularModels.IsUnitIn S (Polynomial.aeval L.formUniformizer f) := by
  obtain ⟨n, q, rfl, hq⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_eq_X_pow_mul_coeff_zero_ne_zero hf
  obtain ⟨h0, h1, h2⟩ := Desingularization.SemistableReduction.LevelSubrings.aeval_formUniformizer_mem_subfieldIntegers_inv_mem L hq
  rw [map_mul, map_pow, Polynomial.aeval_X]
  exact Desingularization.SemistableReduction.LevelSubrings.isUnitIn_mul_of_isUnitIn_of_isUnitIn (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_pow_of_isUnitIn_subalgebra hU n) ⟨hO h1, h0, hO h2⟩

theorem map_aeval_formUniformizer (hmat : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT ρ) (ht : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) (h : L.formUniformizer ∈ L.comapSubalgebra ξ) (f : Polynomial kk) :
    ρs (Polynomial.aeval (⟨L.formUniformizer, h⟩ : L.comapSubalgebra ξ) f) = Polynomial.aeval LT.formUniformizer f := by
  rw [← Polynomial.aeval_algHom_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_formUniformizer_of_residueMapsCompatible L LT ρ hmat ρs ht h]

theorem subfieldIntegers_subset_of_liesOverPoint (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X 𝒳) {S : Subalgebra kk L.formField} {S' : Subalgebra kk LT.formField} (hpin : L.formUniformizer ∈ S)
    (hb : Desingularization.SemistableReduction.SingularLocusIdeals.LiesOverPoint 𝒳 ρs S' S) (hO : LT.subfieldIntegers ⊆ (S' : Set LT.formField)) (hU : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer) :
    L.subfieldIntegers ⊆ (S : Set L.formField) := by
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  obtain ⟨A, hA, hSA, -⟩ := hV.pt H.h𝒳 hb.1
  obtain ⟨hloc, hnorm, -⟩ := hB0.pt ⟨A, hA, hSA⟩
  have hpξ : L.formUniformizer ∈ L.comapSubalgebra ξ := hb.2.1 hpin
  have hU' : Desingularization.LogRegularModels.IsUnitIn S' LT.formUniformizer := by
    have h1 := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isUnitIn_residueImage H.hρs hb.2.1 ⟨L.formUniformizer, hpξ⟩ hU
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_formUniformizer_of_residueMapsCompatible L LT ρ H.mat ρs H.tie hpξ] at h1
    exact ⟨hb.2.2.1 h1.1, h1.2.1, hb.2.2.1 h1.2.2⟩
  refine Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_of_isUnitIn_aeval L hnorm fun f hf => ?_
  have hmem : (Polynomial.aeval L.formUniformizer f : L.formField) ∈ S := by
    have := (Polynomial.aeval (⟨L.formUniformizer, hpin⟩ : S) f).2
    rwa [← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply] at this
  by_contra hn
  have hco : ((Polynomial.aeval (⟨L.formUniformizer, hpξ⟩ : L.comapSubalgebra ξ) f : L.comapSubalgebra ξ) : L.formField) = Polynomial.aeval L.formUniformizer f := by
    rw [← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply]; rfl
  have h2 := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mem_nonUnits_residueImage H.hρs hb.2.1 hloc (Polynomial.aeval (⟨L.formUniformizer, hpξ⟩ : L.comapSubalgebra ξ) f)
    (by rw [hco]; exact ⟨hmem, hn⟩)
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.map_aeval_formUniformizer H.mat H.tie hpξ f] at h2
  exact (hb.2.2.2 h2).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.isUnitIn_aeval_formUniformizer LT hO hU' hf)
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace
