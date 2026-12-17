import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.ResidueMapDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SubalgebraNormalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartDefinedOver
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationDescent
import Desingularization.SemistableReduction.SncBlowups.NormalizedClosurePerfectField
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K ResField : Type u} [Field K] [Algebra g.Eb K] [Field ResField] [Algebra g.Eb ResField]
  {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField} {ξ : Subalgebra g.vE.integer K} {ρ : ξ →ₐ[g.vE.integer] ResField} {ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField}

theorem map_mem_subfieldIntegers (hmat : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT ρ) (ht : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) {y' : L.formField} (hy' : y' ∈ L.subfieldIntegers) :
    ρs ⟨y', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L ξ hy'⟩ ∈ LT.subfieldIntegers := by
  obtain ⟨x, hxE, hx1, hy⟩ := id hy'
  refine ⟨x, by rw [hmat.1]; exact hxE, hx1, ?_⟩
  rw [ht]
  have h1 : L.comapSubalgebraHom ξ ⟨y', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L ξ hy'⟩ = algebraMap g.vE.integer ξ (⟨x, hx1⟩ : g.vE.integer) :=
    Subtype.ext hy
  rw [h1, ρ.commutes]
  rfl

theorem exists_lift_mem_subfieldIntegers (hmat : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT ρ) (ht : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) {y : LT.formField} (hy : y ∈ LT.subfieldIntegers) :
    ∃ y', ∃ hy' : y' ∈ L.subfieldIntegers, ρs ⟨y', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L ξ hy'⟩ = y := by
  obtain ⟨x, hxE, hx1, hyx⟩ := hy
  have hxL : x ∈ L.E := by rw [← hmat.1]; exact hxE
  obtain ⟨y', hy'⟩ := L.base x hxL
  have hO : y' ∈ L.subfieldIntegers := ⟨x, hxL, hx1, hy'⟩
  refine ⟨y', hO, LT.incl.injective ?_⟩
  rw [ht, hyx]
  have h1 : L.comapSubalgebraHom ξ ⟨y', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L ξ hO⟩ = algebraMap g.vE.integer ξ (⟨x, hx1⟩ : g.vE.integer) :=
    Subtype.ext hy'
  rw [h1, ρ.commutes]
  rfl

theorem baseChangeSubalgebra_eq_of_isLocalizationAtUnits {As A' : Subalgebra kk L.formField} (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') : L.baseChangeSubalgebra As = L.baseChangeSubalgebra A' := by
  apply le_antisymm
  · refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le L fun b hb => ?_
    obtain ⟨a, ha, u, hu, hu1, hui, rfl⟩ := (h b).1 hb
    rw [div_eq_mul_inv, map_mul]
    exact mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L ha) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_of_mem_subfieldIntegers L hui)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_mono L h.le

theorem residueImage_baseChangeSubalgebra (ht : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) {O' : Subalgebra kk L.formField} (hO' : O' ≤ L.comapSubalgebra ξ) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage ρ (L.baseChangeSubalgebra O') = LT.baseChangeSubalgebra (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρs O') := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := Desingularization.SemistableReduction.LevelSubrings.ResidueImage.mem_residueImage.1 hx
    obtain ⟨n, c, b, hcb, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L _ _ hf
    have hfe : f = ∑ i, (algebraMap g.vE.integer ξ ⟨c i, (hcb i).1⟩) * L.comapSubalgebraHom ξ ⟨b i, hO' (hcb i).2⟩ := by
      apply Subtype.ext
      rw [e, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hfe, map_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [map_mul, ρ.commutes, ← ht]
    exact mul_mem (Subalgebra.algebraMap_mem _ _)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra LT (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.apply_mem_residueImage _ (hcb i).2))
  · refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le LT fun b hb => ?_
    obtain ⟨f, hf, rfl⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.mem_residueImage.1 hb
    rw [ht]
    exact Desingularization.SemistableReduction.LevelSubrings.ResidueImage.apply_mem_residueImage _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L hf)

structure ResidueMapHypotheses (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField) {ξ : Subalgebra g.vE.integer K} (ρ : ξ →ₐ[g.vE.integer] ResField)
    (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (𝒳 : Desingularization.LogRegularModels.Model kk L.formField) : Prop where
  hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X
  hξ : ξ ∈ X
  hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ
  h𝒳 : Desingularization.LogRegularModels.IsNormalVariety 𝒳
  hξs : L.comapSubalgebra ξ ∈ 𝒳
  hρs : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (L.comapSubalgebra ξ) ρs
  mat : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT ρ
  tie : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs
  lev : Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace X ρ)

structure ChartData (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (ξ : Subalgebra g.vE.integer K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (𝒳 : Desingularization.LogRegularModels.Model kk L.formField) where
  O : Subalgebra g.vE.integer K
  O' : Subalgebra kk L.formField
  hO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O
  hOX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ X
  hL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L O
  hOξ : O ≤ ξ
  hO' : Desingularization.LogRegularModels.IsAffineChart O'
  hO'X : Desingularization.LogRegularModels.spec O' ⊆ 𝒳
  mod : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra O) O'

variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {𝒳 : Desingularization.LogRegularModels.Model kk L.formField}

namespace ChartData
variable (d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ChartData L ξ X 𝒳)

theorem modelChart_le_comapSubalgebra : d.O' ≤ L.comapSubalgebra ξ := d.mod.le.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mono L d.hOξ)

variable (ρ ρs) in
noncomputable def imageChart : Subalgebra g.vE.integer ResField := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage ρ d.O
variable (ρs) in
def imageModelChart : Subalgebra kk LT.formField := Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρs d.O'
variable (ρ) in
noncomputable def normalizedImageChart : Subalgebra g.vE.integer ResField := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (d.imageChart ρ)
variable (ρs) in
def normalizedImageModelChart : Subalgebra kk LT.formField := Desingularization.LogRegularModels.normalization (d.imageModelChart ρs)

theorem imageChart_eq_baseChangeSubalgebra (ht : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) : d.imageChart ρ = LT.baseChangeSubalgebra (d.imageModelChart ρs) :=
  (congrArg (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage ρ) (d.hL.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.baseChangeSubalgebra_eq_of_isLocalizationAtUnits d.mod))).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.residueImage_baseChangeSubalgebra ht d.modelChart_le_comapSubalgebra)

theorem imageModelChart_fg : (d.imageModelChart ρs).FG := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.fg_residueImage d.hO'.1 d.modelChart_le_comapSubalgebra

theorem isFractionWithUnitDenominator_imageModelChart (hmat : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT ρ) (ht : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) : ∀ y ∈ LT.subfieldIntegers, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator LT (d.imageModelChart ρs) y := by
  intro y hy
  obtain ⟨y', hy', rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.exists_lift_mem_subfieldIntegers hmat ht hy
  obtain ⟨a, ha, u, hu, hu1, hui, hu0, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator.exists_eq_div_unit ((d.mod y').1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L d.O hy'))
  have hinv : ρs ⟨u, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L ξ hu1⟩ * ρs ⟨u⁻¹, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L ξ hui⟩ = 1 := by
    rw [← map_mul, ← map_one ρs]
    exact congrArg ρs (Subtype.ext (mul_inv_cancel₀ hu0))
  have hne : ρs ⟨u, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L ξ hu1⟩ ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  refine ⟨ρs ⟨a, d.modelChart_le_comapSubalgebra ha⟩, Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.apply_mem_residueImage _ ha, ρs ⟨u, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L ξ hu1⟩,
    Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.apply_mem_residueImage _ hu, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.map_mem_subfieldIntegers hmat ht hu1, ?_, ?_⟩
  · rw [← eq_inv_of_mul_eq_one_right hinv]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.map_mem_subfieldIntegers hmat ht hui
  · rw [eq_div_iff hne, ← map_mul]
    exact congrArg ρs (Subtype.ext (by show y' * u = a; rw [e, div_mul_cancel₀ _ hu0]))

theorem fg_isChartDefinedOver_isLocalizationAtUnits_imageChart (hmat : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT ρ) (ht : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) :
    (d.imageChart ρ).FG ∧ Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver LT (d.imageChart ρ) ∧ Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits LT (LT.comapSubalgebra (d.imageChart ρ)) (d.imageModelChart ρs) := by
  rw [d.imageChart_eq_baseChangeSubalgebra ht]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_fg_isChartDefinedOver_of_fg d.imageModelChart_fg (d.isFractionWithUnitDenominator_imageModelChart hmat ht)

theorem mem_spec_normalizedImageChart_iff (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X 𝒳) (R' : Subalgebra g.vE.integer ResField) :
    R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.normalizedImageChart ρ) ↔ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace X ρ ∧ ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec d.O, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver X ρ R' R :=
  Desingularization.SemistableReduction.LevelSubrings.ResidueImage.mem_spec_normalization_iff (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g) H.hρ H.hX H.hξ d.hO d.hOX d.hOξ R'

theorem imageChart_le_normalizedImageChart : d.imageChart ρ ≤ d.normalizedImageChart ρ := Desingularization.SemistableReduction.LevelSubrings.ResidueImage.le_normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) _

theorem isChartDefinedOver_normalizedImageChart (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X 𝒳) : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver LT (d.normalizedImageChart ρ) := by
  obtain ⟨t, ht⟩ := d.imageModelChart_fg (ρs := ρs)
  have hCe : d.imageChart ρ = Algebra.adjoin g.vE.integer (LT.incl '' (t : Set LT.formField)) := by
    rw [d.imageChart_eq_baseChangeSubalgebra H.tie, ← ht, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_adjoin]
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.isChartDefinedOver_of_spec_subset_of_minimal LT H.lev (fun R' hR' => ((d.mem_spec_normalizedImageChart_iff H R').1 hR').1) t.finite_toSet
    (fun c hc => ?_) (fun D hD hσ => ?_)
  · refine d.imageChart_le_normalizedImageChart ?_
    rw [hCe]
    exact Algebra.subset_adjoin ⟨c, hc, rfl⟩
  · refine Desingularization.SemistableReduction.LevelSubrings.ResidueImage.normalization_le_of_isNormal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) ?_ hD
    rw [hCe]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, hc, rfl⟩
    exact hσ c hc
end ChartData
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace
