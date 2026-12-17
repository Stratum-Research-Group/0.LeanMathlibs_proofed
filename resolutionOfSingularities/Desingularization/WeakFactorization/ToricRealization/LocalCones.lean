import Desingularization.WeakFactorization.ToricRealization.DivisorSupport
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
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

namespace Desingularization.WeakFactorization.ToricRealization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K}

theorem lift_image_subset (C : MonomialChart X D ξ R) {B : Finset (Fin m → ℤ)} (hB : ∀ b ∈ B, ∀ i, 0 ≤ b i) :
    C.lift '' (B : Set (Fin m → ℤ)) ⊆ C.Q := by
  rintro _ ⟨b, hb, rfl⟩
  exact C.lift_mem (hB b (Finset.mem_coe.mp hb))

theorem blowup_chart_eq [Desingularization.PerfectBaseField k] (C : MonomialChart X D ξ R) {B : Finset (Fin m → ℤ)} (hB : ∀ b ∈ B, ∀ i, 0 ≤ b i)
    {b : Fin m → ℤ} (hb : b ∈ B) {ρ : Finset (Fin m → ℤ)} (hN : normalCone B (divisorSupport ξ R) b = rationalCone ρ) :
    Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart C.A (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e '' (C.lift '' (B : Set (Fin m → ℤ)))) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (C.lift b)) = chartAlgebra C ρ := by
  obtain ⟨M, hM, -, hEq⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.normalizedBlowupChartEqAdjoinSaturation_of_saturated k
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartSaturatedExtension k)
      K _ C.A C.r C.c C.d C.e C.Q C.y C.W C.a₀ (C.lift '' (B : Set (Fin m → ℤ))) (C.lift b) C.isLogChart
      (B.finite_toSet.image _) (lift_image_subset C hB) ⟨b, Finset.mem_coe.mpr hb, rfl⟩
  rw [hEq, chartAlgebra, ← saturation_eq_coneExponents C B hb hN, ← hM]
  rfl

theorem generator_vanish_off_support {σ : Finset (Fin m → ℤ)} (h : rationalCone σ ⊆ coordOrthant (divisorSupport ξ R)) :
    ∀ g ∈ σ, ∀ i, ¬ R ≤ ξ i → g i = 0 := by
  intro g hg i hi
  exact (generator_nonneg_and_vanish h hg).2 i (fun hmem => hi (mem_divisorSupport.mp hmem))

theorem cone_localCone (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) :
    rationalCone (coneAt ξ R) = coordOrthant (divisorSupport ξ R) := by
  rw [localCone_eq, cone_coordGenerators]

theorem mem_normalizedBlowup_iff [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (Δ : RegularFan m) {B : Finset (Fin m → ℤ)}
    (hB : ∀ b ∈ B, ∀ i, 0 ≤ b i)
    (hK1 : ∀ b ∈ B, ∃ ρ ∈ Δ.cones, normalCone B (divisorSupport ξ R) b = rationalCone ρ)
    (hK2 : ∀ σ ∈ Δ.cones, rationalCone σ ⊆ coordOrthant (divisorSupport ξ R) →
      ∃ τ ∈ Δ.cones, σ ⊆ τ ∧ τ.card = (divisorSupport ξ R).card ∧ ∃ b ∈ B, normalCone B (divisorSupport ξ R) b = rationalCone τ)
    (C : MonomialChart X D ξ R) {R' : Subalgebra k K} (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (monomialIdeal D ξ B) ↔ ∃ σ ∈ Δ.cones, rationalCone σ ⊆ rationalCone (coneAt ξ R) ∧ R' ∈ _root_.Desingularization.LogRegularModels.spec (toricAlgebra D ξ R σ) := by
  have hSS := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hNV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hAR : C.A ≤ R :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec C.mem_spec
  have hchart := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.mem_normalizedBlowup_and_le_iff_of_isGeneratedOn
    hSS hNV (W := X) (J := monomialIdeal D ξ B) (A := C.A) (R' := R') hS.is_variety C.spec_subset (C.generates hS B hB)
  have hsub_of : ∀ {ρ : Finset (Fin m → ℤ)} {b : Fin m → ℤ},
      normalCone B (divisorSupport ξ R) b = rationalCone ρ → rationalCone ρ ⊆ coordOrthant (divisorSupport ξ R) := by
    intro ρ b hN
    rw [← hN]
    exact fun v hv => hv.1
  constructor
  · intro h
    obtain ⟨s, ⟨a, ⟨b, hb, rfl⟩, rfl⟩, -, hR'⟩ := hchart.mp ⟨h, hAR.trans hdom.1⟩
    obtain ⟨ρ, hρ, hN⟩ := hK1 b (Finset.mem_coe.mp hb)
    rw [blowup_chart_eq C hB (Finset.mem_coe.mp hb) hN] at hR'
    have hsub := hsub_of hN
    refine ⟨ρ, hρ, ?_, ?_⟩
    · rw [cone_localCone]
      exact hsub
    · exact mem_spec_toricAlgebra_of_chart hS C (generator_vanish_off_support hsub) hR' hdom.1
  · rintro ⟨σ, hσ, hsub, hR'⟩
    rw [cone_localCone] at hsub
    obtain ⟨τ, hτ, hστ, -, b, hb, hN⟩ := hK2 σ hσ hsub
    have h1 := mem_spec_chartAlgebra_of_toric hS C (generator_vanish_off_support hsub) hR' hdom.1
    have h2 := mem_spec_chartAlgebra_of_face C Δ hτ hστ (generator_vanish_off_support (hsub_of hN)) h1
    rw [← blowup_chart_eq C hB hb hN] at h2
    exact (hchart.mpr ⟨_, ⟨_, ⟨b, Finset.mem_coe.mpr hb, rfl⟩, rfl⟩, Units.ne_zero _, h2⟩).1

def CombinatorialCondition (Δ : RegularFan m) (ξ : Fin m → Subalgebra k K) (X : _root_.Desingularization.LogRegularModels.Model k K) (B : Finset (Fin m → ℤ)) : Prop :=
  ∀ R ∈ X, (∀ b ∈ B, ∃ ρ ∈ Δ.cones, normalCone B (divisorSupport ξ R) b = rationalCone ρ) ∧
    ∀ σ ∈ Δ.cones, rationalCone σ ⊆ coordOrthant (divisorSupport ξ R) →
      ∃ τ ∈ Δ.cones, σ ⊆ τ ∧ τ.card = (divisorSupport ξ R).card ∧ ∃ b ∈ B, normalCone B (divisorSupport ξ R) b = rationalCone τ

theorem toricModel_eq_normalizedBlowup [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (Δ : RegularFan m) {B : Finset (Fin m → ℤ)}
    (hB : ∀ b ∈ B, ∀ i, 0 ≤ b i) (hC : CombinatorialCondition Δ ξ X B) : toricModel X D ξ Δ = _root_.Desingularization.LogRegularModels.normalizedBlowup X (monomialIdeal D ξ B) := by
  ext R'
  constructor
  · rintro ⟨R, hR, σ, hσ, hsub, hR', hdom⟩
    obtain ⟨C⟩ := nonempty_monomialChart hS hR
    obtain ⟨hK1, hK2⟩ := hC R hR
    exact (mem_normalizedBlowup_iff hS Δ hB hK1 hK2 C hdom).mpr ⟨σ, hσ, hsub, hR'⟩
  · intro h
    obtain ⟨R, hR, hdom⟩ :=
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup h
    obtain ⟨C⟩ := nonempty_monomialChart hS hR
    obtain ⟨hK1, hK2⟩ := hC R hR
    obtain ⟨σ, hσ, hsub, hR'⟩ := (mem_normalizedBlowup_iff hS Δ hB hK1 hK2 C hdom).mp h
    exact ⟨R, hR, σ, hσ, hsub, hR', hdom⟩

end Desingularization.WeakFactorization.ToricRealization
