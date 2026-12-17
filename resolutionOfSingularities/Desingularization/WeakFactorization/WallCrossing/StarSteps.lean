import Desingularization.WeakFactorization.WallCrossing.ToricModifications.OrbitCenters
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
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
open scoped BigOperators

namespace Desingularization.WeakFactorization.WallCrossing
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans Desingularization.WeakFactorization.StarSubdivision

universe u

private theorem ssA_coord_zero {k K : Type u} [Field k] [Field K] [Algebra k K] {m : ℕ}
    {ξ : Fin m → Subalgebra k K} {R₀ : Subalgebra k K} {σ : Finset (Fin m → ℤ)}
    (h : rationalCone σ ⊆ rationalCone (coneAt ξ R₀)) {v : Fin m → ℤ} (hv : v ∈ σ)
    {i : Fin m} (hi : ¬ R₀ ≤ ξ i) : v i = 0 := by
  obtain ⟨c, -, hc⟩ := h (StarSubdivision.ratVector_mem_cone hv)
  have hci := congrFun hc i
  simp only [StarSubdivision.ratVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
  have hz : ∑ w ∈ coneAt ξ R₀, c w * ((w i : ℤ) : ℚ) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    simp only [coneAt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have hji : i ≠ j := fun e => hi (e ▸ hj)
    simp [hji]
  rw [hz] at hci
  exact_mod_cast hci

private theorem ssA_le_normalization {k K : Type u} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) : A ≤ LogRegularModels.normalization A := by
  intro f hf
  apply Algebra.subset_adjoin
  show IsIntegral A f
  exact isIntegral_algebraMap (R := A) (A := K) (x := (⟨f, hf⟩ : A))

theorem star_step_of_coordinates (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hX : ExistsDivisorCoordinates k) (hD : RayComponentDictionary k)
    (hR : ToricModelRealization k) : StarSubdivisionPermissibleStep k := by
  intro K _ _ X D m ξ Δ₀ Δ₁ Δ₂ τ hsnc hfan h1ref h1proj h2ref h2proj hstar
  have hS := SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hN := SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hC := SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hNBC := SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have A₁ : AdmissibleModel X D (toricModel X D ξ Δ₁) :=
    admissibleModel_toricModel hR hsnc hfan h1ref h1proj
  have A₂ : AdmissibleModel X D (toricModel X D ξ Δ₂) :=
    admissibleModel_toricModel hR hsnc hfan h2ref h2proj
  have hτne : τ.Nonempty := Finset.card_pos.mp (by have := hstar.2.1; omega)
  have hCcoh : LogRegularModels.IsCoherentIdeal (toricModel X D ξ Δ₁)
      (stratumIdeal X D ξ (toricModel X D ξ Δ₁) τ) :=
    isIdeal_stratumIdeal hX hD hsnc hfan h1ref h1proj A₁ hτne
  refine ⟨stratumIdeal X D ξ (toricModel X D ξ Δ₁) τ,
    ToricModifications.permissible_orbit_center hX hD hsnc hfan h1ref h1proj A₁ hτne,
    fun R hR1 h1 => one_mem_stratumIdeal_of_one_mem hX hD hsnc hfan h1ref h1proj A₁ hτne R hR1 h1, ?_⟩
  
  have hB : ∀ R' ∈ LogRegularModels.normalizedBlowup (toricModel X D ξ Δ₁)
      (stratumIdeal X D ξ (toricModel X D ξ Δ₁) τ),
      ∃ T ∈ toricModel X D ξ Δ₂, LogRegularModels.Dominates R' T := by
    intro R' hR'
    obtain ⟨hloc, R, hRV, hdom⟩ :=
      SemistableReduction.RegularSncBlowups.GlobalNormalizedBlowups.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup
        hS hR'
    obtain ⟨R₀, σ, hcw⟩ := mem_toricModel_iff.mp hRV
    obtain ⟨x, hx⟩ := exists_divisorCoordinates hX hsnc hcw.mem
    by_cases hτσ : τ ⊆ σ
    · obtain ⟨b, hb⟩ := Δ₁.3 σ hcw.cone_mem
      have hmono : ∀ ρ ∈ σ, LogCharts.laurentMonomial x (dualVectorOf b ρ) ∈ R := by
        intro ρ hρ
        apply hcw.laurent_monomial_mem hsnc hx
        intro v hv
        rw [pairing_dualVectorOf b (hb hρ) (hb hv)]
        split_ifs <;> norm_num
      obtain ⟨ρ₀, hρ₀, hquot⟩ : ∃ ρ₀ ∈ τ, ∀ ρ ∈ τ,
          LogCharts.laurentMonomial x (dualVectorOf b ρ - dualVectorOf b ρ₀) ∈ R' := by
        by_cases hη : ∃ η, IsConeStratum X D ξ (toricModel X D ξ Δ₁) τ η ∧ R ≤ η
        · obtain ⟨η, hη, hRη⟩ := hη
          have hCR := (stratumIdeal_eq_closure hX hD hsnc hfan h1ref h1proj A₁ hRV hη hRη).trans
            (coneStratum_closure hX hD hsnc hfan h1ref h1proj A₁ hcw hx hb hη hRη).1
          obtain ⟨s, hs, -, hR'spec⟩ :=
            (SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.at_pt hNBC
              A₁.isVariety hCcoh hRV hCR).mp ⟨hR', hdom.1⟩
          obtain ⟨ρ₀, hρ₀, rfl⟩ := hs
          refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
          apply le_of_mem_spec hR'spec
          rw [laurent_monomial_sub]
          exact ssA_le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩))
        · push Not at hη
          have hex : ¬ ∀ ρ ∈ τ, LogCharts.laurentMonomial x (dualVectorOf b ρ) ∈
              LogRegularModels.nonUnits R := by
            intro hall
            obtain ⟨η, hη1, hη2⟩ :=
              exists_coneStratum hD hsnc hfan h1ref h1proj A₁ hcw hx hb hτσ hall
            exact hη η hη1 hη2
          push Not at hex
          obtain ⟨ρ₀, hρ₀, hnu⟩ := hex
          have hmem0 := hmono ρ₀ (hτσ hρ₀)
          have hunit : LogRegularModels.IsUnitIn R (LogCharts.laurentMonomial x (dualVectorOf b ρ₀)) := by
            by_contra hc
            exact hnu (And.intro hmem0 hc)
          refine ⟨ρ₀, hρ₀, fun ρ hρ => hdom.1 ?_⟩
          rw [laurent_monomial_sub, div_eq_mul_inv]
          exact R.mul_mem (hmono ρ (hτσ hρ)) hunit.2.2
      have hR₀R' : LogRegularModels.Dominates R' R₀ := dominates_trans hdom hcw.dominates
      exact star_subdivision_point hfan h1ref hstar hsnc hcw.mem hcw.cone_mem hcw.cone_subset hx hb
        hτσ hρ₀ hloc hR₀R'.1 hR₀R'.2
        (fun χ hχ => hdom.1 (hcw.laurent_monomial_mem hsnc hx χ hχ)) hquot
    · have hσ₂ : σ ∈ Δ₂.cones := (hstar.2.2 σ).mpr (Or.inl ⟨hcw.cone_mem, hτσ⟩)
      exact ⟨R, ChartWitness.mem_toricModel
        ⟨hcw.mem, hσ₂, hcw.cone_subset, hcw.mem_spec_adjoin, hcw.dominates⟩, hdom⟩
  
  have hA : ∀ T ∈ toricModel X D ξ Δ₂, ∃ R'' ∈ LogRegularModels.normalizedBlowup
      (toricModel X D ξ Δ₁) (stratumIdeal X D ξ (toricModel X D ξ Δ₁) τ),
      LogRegularModels.Dominates T R'' := by
    intro T hT
    obtain ⟨R₀, σ₂, hcw₂⟩ := mem_toricModel_iff.mp hT
    obtain ⟨x, hx⟩ := exists_divisorCoordinates hX hsnc hcw₂.mem
    have hTloc : IsLocalSubalgebra T := hcw₂.isLocal
    have hTnorm : IsNormal T :=
      SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties.isNormal_of_mem_variety
        hS hN A₂.isVariety hT
    suffices hsuf : ∃ R ∈ toricModel X D ξ Δ₁, LogRegularModels.Dominates T R ∧
        ∃ g, LogRegularModels.spanIn T (stratumIdeal X D ξ (toricModel X D ξ Δ₁) τ R) =
          LogRegularModels.spanIn T {g} by
      obtain ⟨R, hRV, hTR, hprinc⟩ := hsuf
      exact SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.exists_mem_normalizedBlowup_dominated
        hS hN hC A₁.isVariety hCcoh hRV hTloc hTnorm hTR hprinc
    rcases (hstar.2.2 σ₂).mp hcw₂.cone_mem with ⟨hσ₁, hnot⟩ | ⟨ρ, hρΔ, hnotρ, hρτ, hσeq⟩
    · have hcw₁ : ChartWitness X D ξ Δ₁ R₀ σ₂ T :=
        ⟨hcw₂.mem, hσ₁, hcw₂.cone_subset, hcw₂.mem_spec_adjoin, hcw₂.dominates⟩
      refine ⟨T, hcw₁.mem_toricModel, And.intro le_rfl (fun _ h => h), 1, ?_⟩
      have hCT : stratumIdeal X D ξ (toricModel X D ξ Δ₁) τ T = (T : Set K) := by
        ext f
        exact ⟨fun hf => hf.1, fun hf => And.intro hf (fun η hη hTη =>
          absurd (le_coneStratum hX hD hsnc hfan h1ref h1proj A₁ hcw₁ hx hη hTη).1 hnot)⟩
      rw [hCT, ← span_one T, span_span_of_le (le_refl T)]
    · obtain ⟨b, hb⟩ := Δ₁.3 (ρ ∪ τ) hρτ
      have hτsub : τ ⊆ ρ ∪ τ := Finset.subset_union_right
      have hρsub : ρ ⊆ σ₂ := by rw [hσeq]; exact Finset.subset_insert _ _
      have hsumσ₂ : (∑ v ∈ τ, v) ∈ σ₂ := by rw [hσeq]; exact Finset.mem_insert_self _ _
      have hnonneg : ∀ v ∈ ρ ∪ τ, ∀ i, 0 ≤ v i := fun v hv i => generator_nonneg hfan h1ref hρτ hv i
      have hcone₁ : rationalCone (ρ ∪ τ) ⊆ rationalCone (coneAt ξ R₀) := by
        apply cone_subset_localCone_of_generators
        intro v hv i
        refine ⟨hnonneg v hv i, fun hi => ?_⟩
        rcases Finset.mem_union.mp hv with hvρ | hvτ
        · exact ssA_coord_zero hcw₂.cone_subset (hρsub hvρ) hi
        · have h0 : (∑ w ∈ τ, w) i = 0 := ssA_coord_zero hcw₂.cone_subset hsumσ₂ hi
          rw [Finset.sum_apply] at h0
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun w hw => hnonneg w (hτsub hw) i)).mp h0 v hvτ
      have hpair : ∀ χ : Fin m → ℤ, (∀ v ∈ ρ ∪ τ, 0 ≤ pairing χ v) → ∀ v ∈ σ₂, 0 ≤ pairing χ v := by
        intro χ hχ v hv
        rw [hσeq, Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · rw [pairing_sum_right]
          exact Finset.sum_nonneg (fun w hw => hχ w (hτsub hw))
        · exact hχ v (Finset.mem_union_left _ hv)
      have hle : Algebra.adjoin k (↑R₀ ∪ dualConeMonomials D ξ R₀ (ρ ∪ τ)) ≤ T :=
        (adjoin_dual_monomials_le_iff hsnc hcw₂.mem hx hcone₁ T).mpr
          ⟨hcw₂.dominates.1, fun χ hχ => hcw₂.laurent_monomial_mem hsnc hx χ (hpair χ hχ)⟩
      obtain ⟨R, hRspec, hTR, hRR₀⟩ := exists_centre_dominated hTloc hle
        (fun f hf => Algebra.subset_adjoin (Or.inl hf)) hcw₂.dominates.2
      have hcwR : ChartWitness X D ξ Δ₁ R₀ (ρ ∪ τ) R := ⟨hcw₂.mem, hρτ, hcone₁, hRspec, hRR₀⟩
      refine ⟨R, hcwR.mem_toricModel, hTR, ?_⟩
      by_cases hη : ∃ η, IsConeStratum X D ξ (toricModel X D ξ Δ₁) τ η ∧ R ≤ η
      · obtain ⟨η, hη, hRη⟩ := hη
        have hCR := (stratumIdeal_eq_closure hX hD hsnc hfan h1ref h1proj A₁ hcwR.mem_toricModel hη
          hRη).trans (coneStratum_closure hX hD hsnc hfan h1ref h1proj A₁ hcwR hx hb hη hRη).1
        obtain ⟨ρ₀, hρ₀τ, hρ₀ρ⟩ := Finset.not_subset.mp hnotρ
        refine ⟨LogCharts.laurentMonomial x (dualVectorOf b ρ₀), ?_⟩
        rw [hCR, span_span_of_le hTR.1]
        apply Set.Subset.antisymm
        · apply span_subset_of_subset_span
          rintro _ ⟨ρ', hρ', rfl⟩
          have hq : LogCharts.laurentMonomial x (dualVectorOf b ρ' - dualVectorOf b ρ₀) ∈ T := by
            apply hcw₂.laurent_monomial_mem hsnc hx
            intro v hv
            rw [pairing_sub_left]
            rw [hσeq, Finset.mem_insert] at hv
            rcases hv with rfl | hv
            · rw [pairing_dualVectorOf_sum hb hτsub (hτsub hρ'),
                pairing_dualVectorOf_sum hb hτsub (hτsub hρ₀τ)]
              simp [show ρ' ∈ τ from hρ', hρ₀τ]
            · have hvρ₀ : v ≠ ρ₀ := fun e => hρ₀ρ (e ▸ hv)
              rw [pairing_dualVectorOf b (hb (hτsub hρ')) (hb (Finset.mem_union_left _ hv)),
                pairing_dualVectorOf b (hb (hτsub hρ₀τ)) (hb (Finset.mem_union_left _ hv))]
              simp only [hvρ₀, if_false, sub_zero]
              split_ifs <;> norm_num
          have hfac : LogCharts.laurentMonomial x (dualVectorOf b ρ') =
              LogCharts.laurentMonomial x (dualVectorOf b ρ' - dualVectorOf b ρ₀) *
                LogCharts.laurentMonomial x (dualVectorOf b ρ₀) := by
            rw [← laurent_monomial_add, sub_add_cancel]
          show LogCharts.laurentMonomial x (dualVectorOf b ρ') ∈ _
          rw [hfac]
          exact mul_mem_span (Set.mem_singleton _) hq
        · apply span_subset_of_subset_span
          rintro _ rfl
          exact Submodule.subset_span ⟨ρ₀, hρ₀τ, rfl⟩
      · push Not at hη
        refine ⟨1, ?_⟩
        have hCR : stratumIdeal X D ξ (toricModel X D ξ Δ₁) τ R = (R : Set K) := by
          ext f
          exact ⟨fun hf => hf.1, fun hf => And.intro hf (fun η h1 h2 => absurd h2 (hη η h1))⟩
        rw [hCR, ← span_one R, span_span_of_le hTR.1]
  have hNB := (SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup
    hS hN hC (SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k)
    (SemistableReduction.BirationalAlgebra.ChartProperties.normalizationInvariant k)
    (SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k) A₁.isVariety hCcoh).1
  exact SemistableReduction.BirationalAlgebra.NormalVarietyProperties.eq_of_forall_exists_dominates
    hS A₂.isVariety hNB hA hB

theorem star_step (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : StarSubdivisionPermissibleStep k := by
  exact star_step_of_coordinates k (coordinates_at_points k) (fan_model_dictionary k)
    (toric_model_realization k)

end Desingularization.WeakFactorization.WallCrossing
