import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.InducedPresentationLemmas
import Desingularization.WeakFactorization.LogChartChanges.CoordinatesAtPointWithFree
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.SpectrumOfAway
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem log_monomial_neighborhood : PresentationsExtendToChart k := by
  intro K _ _ X π II R P hX hII hR
  
  obtain ⟨⟨charts, -, -, hcharts, hXeq⟩, -⟩ := hX.is_variety
  obtain ⟨A₀, hA₀mem, hRA₀⟩ := Set.mem_iUnion₂.mp (hXeq ▸ hR)
  have hA₀ : _root_.Desingularization.LogRegularModels.IsAffineChart A₀ := hcharts A₀ hA₀mem
  have hA₀X : _root_.Desingularization.LogRegularModels.spec A₀ ⊆ X := fun R' hR' =>
    hXeq ▸ Set.mem_iUnion₂.mpr ⟨A₀, hA₀mem, hR'⟩
  
  have le_of_spec : ∀ {B R' : Subalgebra k K}, R' ∈ _root_.Desingularization.LogRegularModels.spec B →
      ∀ x ∈ B, x ∈ R' := by
    intro B R' h x hx
    obtain ⟨p, -, rfl⟩ := h
    exact Algebra.subset_adjoin (Or.inl hx)
  
  obtain ⟨Sπ, hSπf, hSπA, -, hSπ⟩ := hX.is_ideal A₀ hA₀ hA₀X
  obtain ⟨f₁, hf₁A, hf₁u, a₀, hL⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.existsLogChartNearPoint
      k K π A₀ R hA₀ hRA₀ ⟨Sπ, hSπf, hSπA, hSπ⟩ P.coordinates
  obtain ⟨hA₁, -, -, -, ⟨hmon, -⟩, -, -, -, hrad⟩ := id hL
  have hRA₁ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_away_of_isUnitIn
    hf₁A hf₁u.2.1 hRA₀ hf₁u
  
  have he : ∀ i, ((P.coordinates.e i : Kˣ) : K) ∈
      Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f₁ := by
    intro i
    apply hmon
    apply Algebra.subset_adjoin
    refine Or.inl (Or.inl ⟨Pi.single i 1, (P.2 _).mpr ?_, ?_⟩)
    · intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    · unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
      rw [Units.coe_prod]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_apply, hj]
      · intro h
        exact absurd (Finset.mem_univ i) h
  have hy : ∀ t, P.coordinates.y t ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f₁ := by
    intro t
    apply hmon
    apply Algebra.subset_adjoin
    exact Or.inl (Or.inr ⟨t, rfl⟩)
  
  obtain ⟨S, hSf, -, -, hS⟩ := hII A₀ hA₀ hA₀X
  have hgenR : _root_.Desingularization.LogRegularModels.spanIn R S =
      _root_.Desingularization.LogRegularModels.spanIn R (minimalGenerators P) := by
    rw [← hS R hRA₀, ← spanIn_presentationGenerators P (fun i => le_of_spec hRA₁ _ (he i))]
    exact P.8
  obtain ⟨T, hTf, hTR, hT⟩ := spanIn_eq_finite_witness hSf (minimalGenerators_finite P) hgenR
  obtain ⟨f₂, hf₂A, hf₂u, hTA⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isUnitIn_subset_away hRA₁ hTf hTR
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away
      (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f₁) f₂,
    (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isChart_away_and_spec_away_eq
      hA₁ hf₂A hf₂u.2.1).1,
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_away_of_isUnitIn
      hf₂A hf₂u.2.1 hRA₁ hf₂u, ?_, ?_⟩
  · intro R'' hR''
    have h1 := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away
      hf₂A hf₂u.2.1 hR'').1
    exact hA₀X (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away
      hf₁A hf₁u.2.1 h1).1
  · intro R'' hR''
    have hR''1 := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away
      hf₂A hf₂u.2.1 hR'').1
    have hR''0 := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away
      hf₁A hf₁u.2.1 hR''1).1
    obtain ⟨C'', hC'', σ, hσ, hσe, hσU, β, hβ1, -, hβ3⟩ :=
      Desingularization.WeakFactorization.LogChartChanges.exists_logCoordinates_at_point_of_chart_with_free k
        (π := π) (πT := π R'')
        hL P.2 hR''1 (hrad R'' hR''1)
    have hII'' : II R'' = _root_.Desingularization.LogRegularModels.spanIn R'' (presentationGenerators P) := by
      rw [hS R'' hR''0, hT R'' (fun x hx => le_of_spec hR'' _ (hTA hx)),
        spanIn_presentationGenerators P (fun i => le_of_spec hR''1 _ (he i))]
    exact exists_induced_presentation P C'' hC'' σ hσ hσe hσU β hβ1 hβ3
      (fun t => le_of_spec hR''1 _ (hy t)) hII''

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
