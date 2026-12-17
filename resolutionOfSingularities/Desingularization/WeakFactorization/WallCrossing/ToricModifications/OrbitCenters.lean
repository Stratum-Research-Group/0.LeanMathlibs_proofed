import Desingularization.WeakFactorization.ToroidalFans.StarSubdivisionStep
import Desingularization.WeakFactorization.WallCrossing.BoundaryConditions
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

namespace Desingularization.WeakFactorization.WallCrossing.ToricModifications
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans Desingularization.WeakFactorization.StarSubdivision

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem exists_log_coordinates_orbit_center (hX : ExistsDivisorCoordinates k) (hD : RayComponentDictionary k) (hS : SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m}
    (hF : IsFanOf X ξ Δ₀) (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (toricModel X D ξ Δ))
    {τ : Finset (Fin m → ℤ)} {R' : Subalgebra k K} (hR' : R' ∈ toricModel X D ξ Δ)
    (h1 : (1 : K) ∉ stratumIdeal X D ξ (toricModel X D ξ Δ) τ R') :
    ∃ Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R' (_root_.Desingularization.LogRegularModels.pullback X D R'), (∀ a, a ∈ Cd.Q ↔ ∀ i, 0 ≤ a i) ∧
      ∃ (S : Finset (Fin Cd.r)) (T : Finset (Fin Cd.c)),
        stratumIdeal X D ξ (toricModel X D ξ Δ) τ R' =
          _root_.Desingularization.LogRegularModels.spanIn R' ((fun i => ((Cd.e i : Kˣ) : K)) '' (S : Set (Fin Cd.r)) ∪ Cd.y '' (T : Set (Fin Cd.c))) := by
  classical
  obtain ⟨R₀, σ, hW⟩ := mem_toricModel_iff.mp hR'
  obtain ⟨x, hx⟩ := exists_divisorCoordinates hX hS hW.mem
  obtain ⟨b, hb⟩ := Δ.unimodular σ hW.cone_mem
  obtain ⟨Cd, hCd⟩ := snc_at_chart hD hS hF hr hp hV hW hx
  refine ⟨Cd, hCd, ?_⟩
  have hη : ∃ η, IsConeStratum X D ξ (toricModel X D ξ Δ) τ η ∧ R' ≤ η := by
    by_contra hne
    push Not at hne
    apply h1
    simp only [stratumIdeal, Set.mem_ofPred_eq]
    exact ⟨R'.one_mem, fun η hη hle => absurd hle (hne η hη)⟩
  obtain ⟨η, hη, hRη⟩ := hη
  have hj : ∀ ρ ∈ τ, ∃ j, _root_.Desingularization.LogRegularModels.IsUnitIn R'
      (LogCharts.laurentMonomial x (dualVectorOf b ρ) / ((Cd.e j : Kˣ) : K)) := by
    intro ρ hρ
    obtain ⟨ζ, hζ, hord⟩ := hη.2.2.2 ρ hρ
    have hζ' : ζ ∈ components (toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) R' := by
      simp only [components, Set.mem_ofPred_eq] at hζ ⊢
      exact ⟨hζ.1, hRη.trans hζ.2.1, hζ.2.2⟩
    obtain ⟨g, hg, hgord, -⟩ := exists_ray hD hS hF hr hp hV hW hx hζ'
    have hρg : ρ = g := order_vector_eq_ray hX hS hW hx hζ' hg hgord hord
    subst hρg
    exact coordinate_order_eq hD hS hF hr hp hV hW hx hb hζ' hg hgord Cd hCd
  refine ⟨Finset.univ.filter (fun i => ∃ ρ ∈ τ, _root_.Desingularization.LogRegularModels.IsUnitIn R'
      (LogCharts.laurentMonomial x (dualVectorOf b ρ) / ((Cd.e i : Kˣ) : K))), ∅, ?_⟩
  rw [stratumIdeal_eq_closure hX hD hS hF hr hp hV hR' hη hRη,
    (coneStratum_closure hX hD hS hF hr hp hV hW hx hb hη hRη).1]
  apply Set.Subset.antisymm
  · apply _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IntegralUnitSeries.spanIn_subset_of_subset_spanIn
    rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨i, hi⟩ := hj ρ hρ
    have hmul : LogCharts.laurentMonomial x (dualVectorOf b ρ) =
        LogCharts.laurentMonomial x (dualVectorOf b ρ) / ((Cd.e i : Kˣ) : K) * ((Cd.e i : Kˣ) : K) :=
      (div_mul_cancel₀ _ (Cd.e i).ne_zero).symm
    beta_reduce
    rw [hmul]
    refine _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.mul_mem_spanIn hi.1 ?_
    refine Set.mem_union_left _ ⟨i, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ρ, hρ, hi⟩
  · apply _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IntegralUnitSeries.spanIn_subset_of_subset_spanIn
    rintro _ (⟨i, hi, rfl⟩ | ⟨l, hl, rfl⟩)
    · rw [Finset.mem_coe, Finset.mem_filter] at hi
      obtain ⟨-, ρ, hρ, hu⟩ := hi
      have hne : LogCharts.laurentMonomial x (dualVectorOf b ρ) ≠ 0 := by
        intro h0
        apply hu.2.1
        rw [h0, zero_div]
      have hmul : ((Cd.e i : Kˣ) : K) =
          (LogCharts.laurentMonomial x (dualVectorOf b ρ) / ((Cd.e i : Kˣ) : K))⁻¹ *
            LogCharts.laurentMonomial x (dualVectorOf b ρ) := by
        rw [inv_div, div_mul_cancel₀ _ hne]
      beta_reduce
      rw [hmul]
      exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.mul_mem_spanIn hu.2.2
        ⟨ρ, Finset.mem_coe.mpr hρ, rfl⟩
    · exact absurd hl (by simp)

theorem permissible_orbit_center (hX : ExistsDivisorCoordinates k) (hD : RayComponentDictionary k) (hS : SncSimplicial X D ξ) {Δ₀ Δ : RegularFan m}
    (hF : IsFanOf X ξ Δ₀) (hr : Δ.IsRefinement Δ₀) (hp : Δ.IsProjectiveOver Δ₀) (hV : AdmissibleModel X D (toricModel X D ξ Δ))
    {τ : Finset (Fin m → ℤ)} (hτ : τ.Nonempty) :
    IsPermissibleCenter (toricModel X D ξ Δ) (_root_.Desingularization.LogRegularModels.pullback X D) (stratumIdeal X D ξ (toricModel X D ξ Δ) τ) := by
  unfold IsPermissibleCenter
  refine ⟨stratumIdeal_regularCentre hX hD hS hF hr hp hV hτ, fun R' hR' h1 => ?_⟩
  exact exists_log_coordinates_orbit_center hX hD hS hF hr hp hV hR' h1

end Desingularization.WeakFactorization.WallCrossing.ToricModifications
