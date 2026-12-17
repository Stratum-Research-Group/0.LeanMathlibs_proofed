import Desingularization.WeakFactorization.ToricRealization.UnitDenominators
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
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

structure MonomialChart (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) where
  A : Subalgebra k K
  r : ℕ
  c : ℕ
  d : ℕ
  e : Fin r → Kˣ
  Q : AddSubmonoid (Fin r → ℤ)
  y : Fin c → K
  W : Fin d → K
  a₀ : Fin r → ℤ
  φ : Fin m → ((Fin r → ℤ) →+ ℤ)
  isLogChart : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (_root_.Desingularization.LogRegularModels.pullback X D) A e Q y W a₀
  spec_subset : _root_.Desingularization.LogRegularModels.spec A ⊆ X
  mem_spec : R ∈ _root_.Desingularization.LogRegularModels.spec A
  up : ∀ R₁ ∈ _root_.Desingularization.LogRegularModels.spec A, ∀ i, R₁ ≤ ξ i → R ≤ ξ i
  order_e : ∀ i, R ≤ ξ i → ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a) = φ i a
  mem_Q : ∀ a, a ∈ Q ↔ ∀ i, R ≤ ξ i → 0 ≤ φ i a
  inj : ∀ a, (∀ i, R ≤ ξ i → φ i a = 0) → a = 0
  surj : ∀ w : Fin m → ℤ, ∃ a, ∀ i, R ≤ ξ i → φ i a = w i

section
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem pullback_eq [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.pullback X D R = D R := by
  exact Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem hS.is_variety hS.is_ideal hR

theorem goodSet_self [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D X := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver
  refine ⟨hS.is_variety, hS.is_ideal, hS.is_variety, ?_, ?_⟩
  · intro R hR
    refine ⟨R, hR, ?_⟩
    unfold _root_.Desingularization.LogRegularModels.Dominates
    exact ⟨le_refl R, fun _ h => h⟩
  · intro R hR
    obtain ⟨C, -⟩ := hS.snc R hR
    unfold _root_.Desingularization.LogRegularModels.IsLogRegular
    rw [pullback_eq hS hR]
    exact ⟨C⟩

theorem local_toric_charts_of_field (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ToricProperties.localToricStructure k
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.noFreeParametersOnStratum k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.unitMonomialExponentMemUnitFaceGroup k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffMonoidFree k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logBlowupPointReparametrization k)

theorem chart_components (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ComponentsEqualChartFacets k := by
  exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.componentsEqualChartFacets k
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k)
    (local_toric_charts_of_field k).toLocalMonomialOrders
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k)
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.krullProperty k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartFaceGeneralization k)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.unitMonomialExponentMemUnitFaceGroup k)

private theorem isBoundaryComponent_congr {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K}
    (h : π η = π' η) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π η ↔ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent π' η := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint _root_.Desingularization.LogRegularModels.IsLogRegular _root_.Desingularization.LogRegularModels.monomials
  rw [h]

theorem mem_components_iff [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) {R ξ' : Subalgebra k K} :
    ξ' ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) R ↔ ∃ i, R ≤ ξ i ∧ ξ i = ξ' := by
  constructor
  · rintro ⟨hX', hle, hb⟩
    obtain ⟨i, rfl⟩ := hS.components.2.2 ξ' hX' ((isBoundaryComponent_congr (pullback_eq hS hX')).1 hb)
    exact ⟨i, hle, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hmem, hb⟩ := hS.components.2.1 i
    exact ⟨hmem, hi, (isBoundaryComponent_congr (pullback_eq hS hmem)).2 hb⟩

theorem order_pullback [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (i : Fin m) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) (ξ i) = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) := by
  have h : _root_.Desingularization.LogRegularModels.pullback X D (ξ i) = D (ξ i) := pullback_eq hS (hS.components.2.1 i).1
  funext x
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord _root_.Desingularization.LogRegularModels.monomials
  rw [h]

theorem monomials_pullback_eq [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) :
    _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X D) R = _root_.Desingularization.LogRegularModels.monomials D R := by
  unfold _root_.Desingularization.LogRegularModels.monomials
  rw [pullback_eq hS hR]

theorem div_mem_iff_order_le [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) {m₁ m₂ : K}
    (h₁ : m₁ ∈ _root_.Desingularization.LogRegularModels.monomials D R) (h₂ : m₂ ∈ _root_.Desingularization.LogRegularModels.monomials D R) :
    m₂ / m₁ ∈ R ↔ ∀ i, R ≤ ξ i → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) m₁ ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) m₂ := by
  rw [← monomials_pullback_eq hS hR] at h₁ h₂
  rw [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.div_mem_iff_ord_le k (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k)
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.krullProperty k) K X D X (goodSet_self hS) R hR m₁ h₁ m₂ h₂]
  constructor
  · intro h i hi
    have h' := h (ξ i) ((mem_components_iff hS).2 ⟨i, hi, rfl⟩)
    rwa [order_pullback hS i] at h'
  · intro h ξ' hξ'
    obtain ⟨i, hi, rfl⟩ := (mem_components_iff hS).1 hξ'
    rw [order_pullback hS i]
    exact h i hi

theorem nonempty_monomialChart [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) :
    Nonempty (MonomialChart X D ξ R) := by
  classical
  have hg : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D X := goodSet_self hS
  have hLT := local_toric_charts_of_field k
  have hCF := chart_components k
  obtain ⟨A, r, c, d, e, Q, y, W, a₀, hA, hAX, hRA, hunit, hstr⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts.exists_isEtaleLogChart_unitFace_eq_zero (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k) hLT
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k) hg hR
  obtain ⟨hfac, -, -, hsat⟩ := hCF K X D X A r c d e Q y W a₀ hg hA hAX R hRA
  have hφ : ∀ i, R ≤ ξ i → ∃ ψ : (Fin r → ℤ) →+ ℤ, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsFacetFunctional (↑Q) ψ ∧
      ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a) = ψ a := by
    intro i hi
    obtain ⟨ψ, hψ, -, hord⟩ := hfac (ξ i) ((mem_components_iff hS).2 ⟨i, hi, rfl⟩)
    exact ⟨ψ, hψ, fun a => by rw [← order_pullback hS i]; exact hord a⟩
  let φ : Fin m → ((Fin r → ℤ) →+ ℤ) := fun i => if h : R ≤ ξ i then (hφ i h).choose else 0
  have hφord : ∀ i, R ≤ ξ i → ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a) = φ i a := by
    intro i h a
    simp only [φ, dif_pos h]
    exact (hφ i h).choose_spec.2 a
  have hφfac : ∀ i, R ≤ ξ i → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsFacetFunctional (↑Q) (φ i) := by
    intro i h
    simp only [φ, dif_pos h]
    exact (hφ i h).choose_spec.1
  have hmemQ : ∀ a, a ∈ Q ↔ ∀ i, R ≤ ξ i → 0 ≤ φ i a := by
    intro a
    constructor
    · intro ha i hi
      exact (hφfac i hi).1 a ha
    · intro h
      obtain ⟨a₁, ha₁, a₂, ha₂, hu, rfl⟩ := hsat a (fun ξ' hξ' => by
        obtain ⟨i, hi, rfl⟩ := (mem_components_iff hS).1 hξ'
        rw [order_pullback hS i, hφord i hi]
        exact h i hi)
      rw [hunit a₂ ha₂ hu, sub_zero]
      exact ha₁
  have hinj : ∀ a, (∀ i, R ≤ ξ i → φ i a = 0) → a = 0 := by
    intro a h
    have h1 : a ∈ Q := (hmemQ a).2 fun i hi => by rw [h i hi]
    have h2 : -a ∈ Q := (hmemQ (-a)).2 fun i hi => by rw [map_neg, h i hi, neg_zero]
    exact hunit a h1 (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts.isU_laurentMonomial_of_neg_mem hA hRA h1 h2)
  have hsnc : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X D) R := by
    unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings
    rw [pullback_eq hS hR]
    exact hS.snc R hR
  have hlat := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.BoundaryComponents.monomialLattice_eq_top_of_snc
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint k) (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monoidMonomialsAreMonomial k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartFaceGeneralization k) (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k) hg hR hsnc
  have hsurj : ∀ w : Fin m → ℤ, ∃ a, ∀ i, R ≤ ξ i → φ i a = w i := by
    intro w
    let l : ↑(Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) R) → ℤ :=
      fun ξ' => w (Classical.choose ((mem_components_iff hS).1 ξ'.2))
    obtain ⟨m₁, hm₁, m₂, hm₂, hl⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.exists_mono_ord_sub_of_mem_monomialLattice
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k) hLT hg hR l (by rw [hlat]; exact AddSubgroup.mem_top l)
    obtain ⟨a₁, -, hu₁⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.BoundaryComponents.exists_isUnit_div_laurentMonomial
      (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k) hA hRA hm₁
    obtain ⟨a₂, -, hu₂⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.BoundaryComponents.exists_isUnit_div_laurentMonomial
      (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k) hA hRA hm₂
    refine ⟨a₁ - a₂, fun i hi => ?_⟩
    have hmem : ξ i ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) R := (mem_components_iff hS).2 ⟨i, hi, rfl⟩
    have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (ξ i) := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem hS.is_variety (hS.components.2.1 i).1
    have hbc : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X D) (ξ i) := hmem.2.2
    have hord : ∀ {mj : K} {aj : Fin r → ℤ},
        _root_.Desingularization.LogRegularModels.IsUnitIn R (mj / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e aj) →
        Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) (ξ i) mj = φ i aj := by
      intro mj aj hu
      rw [Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.ord_eq_of_isUnit_div hLT hpt hbc
        (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.laurentMonomial_ne_zero e aj)
        (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isUnitIn_of_le hi hu), order_pullback hS i, hφord i hi]
    have key := hl ⟨ξ i, hmem⟩
    rw [hord hu₁, hord hu₂] at key
    rw [map_sub, ← key]
    show w (Classical.choose ((mem_components_iff hS).1 hmem)) = w i
    congr 1
    obtain ⟨_, hj⟩ := Classical.choose_spec ((mem_components_iff hS).1 hmem)
    exact hS.components.1 hj
  refine ⟨⟨A, r, c, d, e, Q, y, W, a₀, φ, hA, hAX, hRA, ?_, fun i hi a => hφord i hi a, hmemQ, hinj, hsurj⟩⟩
  intro R₁ hR₁ i h
  obtain ⟨hmemX, hbD⟩ := hS.components.2.1 i
  exact hstr R₁ hR₁ (ξ i) ⟨hmemX, ((isBoundaryComponent_congr (pullback_eq hS hmemX)).2 hbD).1⟩ h

end

section
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

def monomialIdeal (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ : Fin m → Subalgebra k K) (B : Finset (Fin m → ℤ)) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => _root_.Desingularization.LogRegularModels.spanIn R {f | f ∈ _root_.Desingularization.LogRegularModels.monomials D R ∧ ∃ b ∈ B, ∀ i, R ≤ ξ i → b i ≤ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) f}

variable {R : Subalgebra k K}

noncomputable def MonomialChart.lift (C : MonomialChart X D ξ R) (b : Fin m → ℤ) : Fin C.r → ℤ := Classical.choose (C.surj b)

theorem MonomialChart.lift_spec (C : MonomialChart X D ξ R) (b : Fin m → ℤ) : ∀ i, R ≤ ξ i → C.φ i (C.lift b) = b i := by
  exact Classical.choose_spec (C.surj b)

theorem MonomialChart.order_monomial (C : MonomialChart X D ξ R) {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ _root_.Desingularization.LogRegularModels.spec C.A) {i : Fin m} (hi : R₁ ≤ ξ i)
    (a : Fin C.r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) = C.φ i a := by
  exact C.order_e i (C.up R₁ hR₁ i hi) a

theorem MonomialChart.monomial_mem_monomials [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (C : MonomialChart X D ξ R) {R₁ : Subalgebra k K}
    (hR₁ : R₁ ∈ _root_.Desingularization.LogRegularModels.spec C.A) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ _root_.Desingularization.LogRegularModels.monomials D R₁ := by
  have h := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.laurentMonomial_mem_monomials_of_isEtaleLogChart C.isLogChart hR₁
    (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.pull_subset hS.is_variety hS.is_ideal R₁) ha
  rwa [monomials_pullback_eq hS (C.spec_subset hR₁)] at h

theorem MonomialChart.lift_mem (C : MonomialChart X D ξ R) {b : Fin m → ℤ} (hb : ∀ i, 0 ≤ b i) : C.lift b ∈ C.Q := by
  exact (C.mem_Q _).2 fun i hi => by rw [C.lift_spec b i hi]; exact hb i

theorem MonomialChart.generates [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (C : MonomialChart X D ξ R) (B : Finset (Fin m → ℤ))
    (hB : ∀ b ∈ B, ∀ i, 0 ≤ b i) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn C.A (monomialIdeal D ξ B) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e '' (C.lift '' (B : Set (Fin m → ℤ)))) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨hle, -⟩ := C.isLogChart.2.2.2.2.1
    exact hle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, C.lift_mem (hB b hb), rfl⟩)))
  · intro R₁ hR₁
    have hR₁X : R₁ ∈ X := C.spec_subset hR₁
    show _root_.Desingularization.LogRegularModels.spanIn R₁ _ = _root_.Desingularization.LogRegularModels.spanIn R₁ _
    unfold _root_.Desingularization.LogRegularModels.spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f ⟨hf, b, hb, hle⟩
      have hg := C.monomial_mem_monomials hS hR₁ (C.lift_mem (hB b hb))
      have hdiv := (div_mem_iff_order_le hS hR₁X hg hf).2 (fun i hi => by
        rw [C.order_monomial hR₁ hi, C.lift_spec b i (C.up R₁ hR₁ i hi)]
        exact hle i hi)
      have hsm : (⟨_, hdiv⟩ : R₁) • Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (C.lift b) = f := by
        change f / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (C.lift b) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (C.lift b) = f
        exact div_mul_cancel₀ f (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.laurentMonomial_ne_zero _ _)
      rw [SetLike.mem_coe, ← hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.lift b, ⟨b, hb, rfl⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      apply Submodule.subset_span
      refine ⟨C.monomial_mem_monomials hS hR₁ (C.lift_mem (hB b hb)), b, hb, fun i hi => ?_⟩
      rw [C.order_monomial hR₁ hi, C.lift_spec b i (C.up R₁ hR₁ i hi)]

theorem isIdeal_monomialIdeal [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (B : Finset (Fin m → ℤ)) (hB : ∀ b ∈ B, ∀ i, 0 ≤ b i)
    (hne : B.Nonempty) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (monomialIdeal D ξ B) := by
  apply Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isIdealSheaf_of_locally_generated (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k)
  intro R hR
  obtain ⟨C⟩ := nonempty_monomialChart hS hR
  obtain ⟨b, hb⟩ := hne
  exact ⟨C.A, _, C.isLogChart.1, C.mem_spec, C.generates hS B hB, _, ⟨C.lift b, ⟨b, hb, rfl⟩, rfl⟩,
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.laurentMonomial_ne_zero _ _⟩

theorem isMonomialIdeal_monomialIdeal (B : Finset (Fin m → ℤ)) (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsMonomialIdeal D (monomialIdeal D ξ B) R := by
  simp only [_root_.Desingularization.LogRegularModels.IsMonomialIdeal, monomialIdeal, _root_.Desingularization.LogRegularModels.spanIn]
  congr 1
  apply le_antisymm
  · apply Submodule.span_mono
    intro f hf
    exact ⟨Submodule.subset_span hf, hf.1⟩
  · rw [Submodule.span_le]
    intro f hf
    exact hf.1

end

end Desingularization.WeakFactorization.ToricRealization
