import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.NormalizationSpreading
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizedImageChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadNormalizedBlowup
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K ResField : Type u} [Field K] [Algebra g.Eb K] [Field ResField] [Algebra g.Eb ResField]
  {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField} {ξ : Subalgebra g.vE.integer K} {ρ : ξ →ₐ[g.vE.integer] ResField} {ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField}
  {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K}

theorem exists_chartData_mem_spec_chart (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) (hRξ : L.comapSubalgebra R ≤ L.comapSubalgebra ξ) :
    ∃ d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ChartData L ξ X sp.𝒳, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec d.O := by
  obtain ⟨s, -, hs, hcov⟩ := sp.cov
  have hR' := hR
  rw [hcov] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := by
    rw [hcov]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  obtain ⟨A', hA', hA'X, hmod⟩ := sp.chart A (hs A hA).1 hAX (hs A hA).2
  have hAR : A ≤ R := ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).spec_iff.1 hRA).2.1
  have hAξ : A ≤ ξ := (le_of_eq (hs A hA).2).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le L fun b hb => hRξ (hAR hb))
  exact ⟨⟨A, A', (hs A hA).1, hAX, (hs A hA).2, hAξ, hA', hA'X, hmod⟩, hRA⟩

variable {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X}

theorem exists_chartData_mem_spec_normalizedImageChart (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X sp.𝒳) {R' : Subalgebra g.vE.integer ResField} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace X ρ) :
    ∃ d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ChartData L ξ X sp.𝒳, R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.normalizedImageChart ρ) := by
  obtain ⟨R, hb, -⟩ := id hR'
  obtain ⟨d, hd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.exists_chartData_mem_spec_chart sp hb.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mono L hb.2.1)
  exact ⟨d, (d.mem_spec_normalizedImageChart_iff H R').2 ⟨hR', R, hd, hb⟩⟩

theorem comapSubalgebra_mem_restrictSpace (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X sp.𝒳) {R' : Subalgebra g.vE.integer ResField} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace X ρ) :
    LT.comapSubalgebra R' ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace sp.𝒳 ρs := by
  obtain ⟨d, P, hP, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.exists_chartData_mem_spec_normalizedImageChart H hR'
  exact ((d.mem_spec_normalizedImageModelChart_iff H _).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.comapSubalgebra_localizationAt_mem_spec (d.isChartDefinedOver_normalizedImageChart H) (d.isLocalizationAtUnits_normalizedImageChart H) hP)).1

theorem isPointDefinedOver_of_isVertical (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X sp.𝒳) {R' : Subalgebra g.vE.integer ResField} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace X ρ)
    (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R') : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver LT R' := by
  obtain ⟨d, P, hP, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.exists_chartData_mem_spec_normalizedImageChart H hR'
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.seriesIsOfLevel_refinement kk g ResField LT (d.normalizedImageChart ρ) P hP (d.isChartDefinedOver_normalizedImageChart H) hV).1

theorem formUniformizer_mem_of_mem_restrictSpace (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X sp.𝒳) {S' : Subalgebra kk LT.formField} (hS' : S' ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace sp.𝒳 ρs) : LT.formUniformizer ∈ S' := by
  obtain ⟨S, hb, -⟩ := hS'
  have hp := sp.pin S hb.1
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_formUniformizer_of_residueMapsCompatible L LT ρ H.mat ρs H.tie (hb.2.1 hp)]
  exact hb.2.2.1 (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.apply_mem_residueImage _ hp)

theorem exists_eq_comapSubalgebra_of_mem_restrictSpace (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X sp.𝒳) {S' : Subalgebra kk LT.formField} (hS' : S' ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace sp.𝒳 ρs)
    (hO : LT.subfieldIntegers ⊆ (S' : Set LT.formField)) : ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace X ρ, S' = LT.comapSubalgebra R' := by
  obtain ⟨S, hb, -⟩ := id hS'
  have hOS : L.subfieldIntegers ⊆ (S : Set L.formField) := by
    by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
    · obtain ⟨R, -, -, rfl⟩ := sp.vert S hb.1 hv
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L R
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.subfieldIntegers_subset_of_liesOverPoint H (sp.pin S hb.1) hb hO (by by_contra h; exact hv ⟨sp.pin S hb.1, h⟩)
  obtain ⟨R, hR, rfl⟩ := sp.loc S hb.1 hOS
  obtain ⟨d, hd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.exists_chartData_mem_spec_chart sp hR hb.2.1
  obtain ⟨p, hp, rfl⟩ := hd
  have hSO' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.comapSubalgebra_localizationAt_mem_spec d.hL d.mod hp
  have hS'N := (d.mem_spec_normalizedImageModelChart_iff H S').2 ⟨hS', _, hSO', hb⟩
  obtain ⟨q, hq, hSq⟩ := (d.isLocalizationAtUnits_normalizedImageChart H).mem_spec_of_subfieldIntegers_subset hS'N hO
  obtain ⟨P, hP, hPq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isPrime_comap_eq LT (d.isChartDefinedOver_normalizedImageChart H) hq
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (d.normalizedImageChart ρ) P, ((d.mem_spec_normalizedImageChart_iff H _).1 ⟨P, hP, rfl⟩).1, by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap LT (d.isChartDefinedOver_normalizedImageChart H) hP, hPq, hSq]⟩

theorem exists_isVertical_eq_comapSubalgebra_of_mem_nonUnits (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X sp.𝒳) {S' : Subalgebra kk LT.formField} (hS' : S' ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace sp.𝒳 ρs)
    (hv : LT.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S') : ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace X ρ, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' ∧ S' = LT.comapSubalgebra R' := by
  have hO : LT.subfieldIntegers ⊆ (S' : Set LT.formField) := by
    obtain ⟨S, hb, -⟩ := id hS'
    have hp := sp.pin S hb.1
    have hvS : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S := ⟨hp, fun hU => hv.2 (by
      have h1 := Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.isUnitIn_residueImage H.hρs hb.2.1 ⟨L.formUniformizer, hb.2.1 hp⟩ hU
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_formUniformizer_of_residueMapsCompatible L LT ρ H.mat ρs H.tie (hb.2.1 hp)] at h1
      exact ⟨hb.2.2.1 h1.1, h1.2.1, hb.2.2.1 h1.2.2⟩)⟩
    obtain ⟨R, -, -, rfl⟩ := sp.vert S hb.1 hvS
    intro y hy
    obtain ⟨y', hy', rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.exists_lift_mem_subfieldIntegers H.mat H.tie hy
    exact hb.2.2.1 (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.apply_mem_residueImage _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L R hy'))
  obtain ⟨R', hR', e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.exists_eq_comapSubalgebra_of_mem_restrictSpace H hS' hO
  exact ⟨R', hR', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isVertical_of_formUniformizer_mem_nonUnits LT (by rw [← e]; exact hv), e⟩

theorem isNormalVariety_restrictSpace (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X sp.𝒳) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace sp.𝒳 ρs) :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.normalizedClosureProperties sp.𝒳 (L.comapSubalgebra ξ) ρs H.h𝒳 H.hξs H.hρs).1

noncomputable def spreadNormalizedImage (H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT ρ ρs X sp.𝒳) : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut LT (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace X ρ) where
  𝒳 := Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace sp.𝒳 ρs
  var := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.isNormalVariety_restrictSpace H
  pin := fun _ hS' => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.formUniformizer_mem_of_mem_restrictSpace H hS'
  sub := fun _ hR' => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.comapSubalgebra_mem_restrictSpace H hR'
  lev := fun _ hR' hV => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.isPointDefinedOver_of_isVertical H hR' hV
  cov := H.lev
  vert := fun _ hS' hv => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.exists_isVertical_eq_comapSubalgebra_of_mem_nonUnits H hS' hv
  loc := fun _ hS' hO => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.exists_eq_comapSubalgebra_of_mem_restrictSpace H hS' hO
  chart := fun _ hA hAX hAL => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_affineChart_subset_of_comapSubalgebra_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.isNormalVariety_restrictSpace H) hA hAL fun _ hR => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.comapSubalgebra_mem_restrictSpace H (hAX hR)

theorem normalizedBlowup_eq_model_of_isIdealForm (sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {𝔰 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔰I : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔰)
    (hdn : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp (fun R => (R : Set K)) 𝔰) : Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰 = sp.𝒳 := by
  have hBa := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk
  have h1 : ∀ S ∈ sp.𝒳, (1 : L.formField) ∈ 𝔰 S := by
    intro S hS
    by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
    · obtain ⟨R, hR, -, rfl⟩ := sp.vert S hS hv
      rw [(hdn.1 R hR).2]
      show L.incl 1 ∈ R
      rw [map_one]; exact R.one_mem
    · exact hdn.2 S hS (by by_contra h; exact hv ⟨sp.pin S hS, h⟩)
  have hin : ∀ S ∈ sp.𝒳, S ∈ Desingularization.LogRegularModels.normalizedBlowup sp.𝒳 𝔰 := fun S hS => (hN.of_princ sp.var h𝔰I hS).2
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isPrincipalAt_of_one_mem (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI sp.var h𝔰I hS) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.spanIn_eq_self_of_isCoherentIdeal hV hI sp.var h𝔰I hS) (h1 S hS))
  have hnv := (hN.var sp.var h𝔰I).1
  refine Set.Subset.antisymm (fun T hT => ?_) hin
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := id hT
  obtain ⟨A1, -, hTA1, -⟩ := hV.pt hnv hT
  have e : T = R' := hV.dom_eq hnv hT (hin R' hR') (hBa.spec_iff.1 hTA1).1 ⟨le_rfl, subset_rfl⟩ hd
  rw [e]; exact hR'
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
theorem normalizationSpreadsOut {kk : Type u} [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationSpreadsOut g := by
  intro A ξ c D L LT B ρs _ _ hB hmat htie hρs hSL
  obtain ⟨sp, 𝔰, -, h𝔰I, -, hdn, hBX⟩ := hB.sp
  have hBX' : B.F.X = sp.𝒳 := hBX.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.normalizedBlowup_eq_model_of_isIdealForm sp h𝔰I hdn)
  have hXe : D.F'.X = Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace A.variety D.ρ := D.res.X_eq
  rw [hXe] at hSL
  have H : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.ResidueMapHypotheses L LT D.ρ ρs A.variety sp.𝒳 :=
    ⟨A.F.var, D.res.mem, D.res.res, sp.var, sp.sub ξ D.res.mem, hρs, hmat, htie, hSL⟩
  rw [hXe, hBX']
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.RestrictedSpace.spreadNormalizedImage H, rfl⟩
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
