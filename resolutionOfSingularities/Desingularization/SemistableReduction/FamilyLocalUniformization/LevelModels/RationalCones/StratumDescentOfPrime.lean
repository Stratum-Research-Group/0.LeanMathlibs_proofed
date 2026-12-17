import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StratumDescentLogRegular
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CellChartOfStratumDescent
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isLogRegular_of_mem_spec (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra R)) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R))
    (he : ∀ i, (C.e i : K) ∈ Set.range L.incl) (hy : ∀ i, C.y i ∈ Set.range L.incl) (hW : ∀ i, C.W i ∈ Set.range L.incl)
    (τ : Fin C.m → Fin C.r → ℤ) (hτ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L.ϖ ^ τ s i)
    {η : Subalgebra kk L.formField} (hηspec : η ∈ Desingularization.LogRegularModels.spec (L.comapSubalgebra R)) : Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal η := by
  classical
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  choose ys hys using hy
  choose Ws hWs using hW
  let C' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p L R hF hV hP C he ys hys Ws hWs τ hτ
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C'.bdry
  have hmR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀ ∈ L.comapSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C' ha₀Q
  have hrad1 : Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀} := hrad
  let π₀ : Desingularization.LogRegularModels.IdealSheaf kk L.formField := fun R'' => Desingularization.LogRegularModels.spanIn R'' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}
  have hrad0 : Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (π₀ (L.comapSubalgebra R)) :=
    hrad1.trans (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.rad_spanIn (L.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}).symm
  let C₀ : Desingularization.LogRegularModels.LogCoordinates (L.comapSubalgebra R) (π₀ (L.comapSubalgebra R)) := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.logCoordOfRadEq C' hrad0
  obtain ⟨A₀, hA₀, hRA₀⟩ := hpt
  obtain ⟨f, hfA₀, hfU, hmf⟩ :=
    hB.spread hRA₀ (Set.finite_singleton (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀)) (Set.singleton_subset_iff.2 hmR)
  have hA₁ := hB.away_chart hA₀ hfA₀ hfU.2.1
  have hRA₁ : L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) := by rw [hA₁.2]; exact ⟨hRA₀, hfU⟩
  have hGen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) π₀ {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀} := ⟨hmf, fun _ _ => rfl⟩
  obtain ⟨s, hsA₁, hsU, (a₀' : Fin C'.r → ℤ), (hLC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π₀ (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s) C'.e C'.Q C'.y C'.W a₀')⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.existsLogChartNearPoint kk p L.formField π₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) (L.comapSubalgebra R) hA₁.1 hRA₁
      ⟨{Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}, Set.finite_singleton _, hGen⟩ C₀
  have hA := hB.away_chart hA₁.1 hsA₁ hsU.2.1
  have hRA : L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s) := by rw [hA.2]; exact ⟨hRA₁, hsU⟩
  have hηA : η ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s) := hB.trans hRA hηspec
  have hRη : L.comapSubalgebra R ≤ η := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hηspec
  have hradA := hLC.2.2.2.2.2.2.2.2
  have ha₀'Q : a₀' ∈ C'.Q := hLC.2.2.2.2.2.2.1
  have hm'R : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀' ∈ L.comapSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C' ha₀'Q
  have hradR : Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀'} := hrad0.trans (hradA _ hRA)
  have hpR : L.formUniformizer ∈ L.comapSubalgebra R := by
    show L.incl L.formUniformizer ∈ R
    rw [Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_algebraMap_carrier_uniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ L.lt.le
  have hradη : Desingularization.LogRegularModels.radical η (π₀ η) = Desingularization.LogRegularModels.radical η (L.uniformizerIdeal η) := by
    rw [hradA η hηA]
    refine (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.radical_boundary_eq_radical_singleton_of_le (π := L.uniformizerIdeal) hRη ?_ ?_ ?_ hm'R hradR).symm
    · exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.spanIn_subset_of_subset _ (Set.singleton_subset_iff.2 hpR)
    · intro x hx
      exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.spanIn_subset_of_le hRη _ hx
    · intro x hx
      have hx' : x ∈ Submodule.span η ({L.formUniformizer} : Set L.formField) := hx
      have h1 : L.formUniformizer ∈ Submodule.span (L.comapSubalgebra R) ({L.formUniformizer} : Set L.formField) := Submodule.subset_span rfl
      have hsub : ({L.formUniformizer} : Set L.formField) ⊆ L.uniformizerIdeal (L.comapSubalgebra R) := Set.singleton_subset_iff.2 h1
      exact Submodule.span_mono hsub hx'
  obtain ⟨C'', -, -, -, -, -, -⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.logChartPointHasLogCoord kk p L.formField π₀ _ _ _ _ C'.e C'.Q C'.y C'.W a₀' hLC η hηA
  exact ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.logCoordOfRadEq C'' hradη⟩

theorem stratumDescends_of_levelStratumIdealPrime (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)
    (R : Subalgebra g.vE.integer K) (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) (hGL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R)
    (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra R)) (hLevelStratumIdealPrime : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescends L R := by
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L.toDiscretelyValuedSubfield C.t ht
  have hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨_, C.maxl.symm⟩
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumDescends_of_isLogRegular L hV hP hLevelStratumIdealPrime hOM hI
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLogRegular_of_mem_spec p L R hF hV hP hpt C he hy hW τ hτ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_stratum_iff L R hLevelStratumIdealPrime).1)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
