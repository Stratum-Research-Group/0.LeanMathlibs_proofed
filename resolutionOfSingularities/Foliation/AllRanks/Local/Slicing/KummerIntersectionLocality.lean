import Foliation.AllRanks.Local.Slicing.AffineChartModel
import Foliation.AllRanks.Local.Slicing.SlicingLemmaFromOpenSteps
import Foliation.AllRanks.Local.TowerCharts.RationalChartBlowup

universe u

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts Slicing IsLocalRing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem kummerIntersectionLocal : KummerIntersectionLocal.{u} k Ω := by
  intro n ρ E _ _ D C X al cg p0 A1 hS _
  classical
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hv := hS.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity
  have hc := TowerCharts.rationalChartBlowupNoFrame n ρ k Ω E D hv hS.standingConventions C hS.isOfRationalType (baseRingAsSubalgebra D) (pointOfBaseData hv) (isLinkedToModel_baseRingAsSubalgebra_pointOfBaseData hv)
  obtain ⟨W₁, ⟨J, hJ, rfl⟩, y₁, hy₁, hcent, hyS, JA, -, -, -, hnote⟩ := hc.blowup
  have hsn := hc.Sn_isWeakKummerData y₁ hcent hyS
  have hA := hS.isOfRationalType.2.1
  obtain ⟨-, hHL, -, -, -⟩ := hS.isOfRationalType.1.isHenselizationAtOrigin

  have hKt : ∀ z ∈ D.K, z ∈ C.chartGaloisExtension := fun z hz => C.chartGaloisExtension.algebraMap_mem ⟨z, hz⟩
  have hyO : Statement.mapToExtension D.K y₁ = chartIntersectBase C := by
    ext z
    refine (Set.ext_iff.mp hyS z).trans ?_
    constructor
    · rintro ⟨⟨hR, -⟩, hK⟩; exact ⟨hR, hK⟩
    · rintro ⟨hR, hK⟩; exact ⟨⟨hR, hKt z hK⟩, hK⟩

  have hn1 : ∀ i, C.kummerRoots i = chartBoundaryFin C i := by
    intro i
    induction i using Fin.addCases with
    | left i => simp [RationalChart.kummerRoots, chartBoundaryFin, chartBoundary, RationalChart.boundary]
    | right i => simp [RationalChart.kummerRoots, chartBoundaryFin, chartBoundary, RationalChart.boundary]
  have hrange : Set.range C.kummerRoots = Set.range (chartBoundary C) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      rw [hn1]
      exact ⟨_, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨finSumFinEquiv b, ?_⟩
      rw [hn1]
      simp [chartBoundaryFin]

  have hxp0 : ∀ i, ((C.monomialParam i : C.R) : E) ≠ 0 := by
    intro i h
    apply hA.2.2.2.1 i
    have : C.monomialParam i = 0 := Subtype.ext h
    rw [this, map_zero]
  have hKnKt : ∀ z ∈ (IntermediateField.adjoin D.K ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (chartBoundary C))), z ∈ C.chartGaloisExtension := by
    intro z hz
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
    rintro w (hw | ⟨b, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl hw)))
    · rcases b with i | i
      · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
      · have hn : D.n i ∈ C.chartGaloisExtension := IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))
        have hx : C.laurentMonomial (C.boundaryExponent i) ∈ C.chartGaloisExtension := by
          unfold RationalChart.laurentMonomial
          refine prod_mem fun j _ => zpow_mem ?_ _
          exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
        have hx0 : C.laurentMonomial (C.boundaryExponent i) ≠ 0 := by
          unfold RationalChart.laurentMonomial
          exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hxp0 j)
        have e : chartBoundary C (.inr i) = D.n i / C.laurentMonomial (C.boundaryExponent i) := by
          rw [hA.2.2.2.2.2.2.2.2.2 i, mul_div_cancel_right₀ _ hx0]
          rfl
        rw [e]
        exact div_mem hn hx
  have hSn : C.Sn = C.R ⊓ ((IntermediateField.adjoin D.K
      ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (chartBoundary C))).restrictScalars k).toSubalgebra := by
    ext z
    show (z ∈ C.R ∧ z ∈ C.chartGaloisExtension) ∧ z ∈ (IntermediateField.adjoin D.K ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range C.kummerRoots)) ↔
      z ∈ C.R ∧ z ∈ (IntermediateField.adjoin D.K ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (chartBoundary C)))
    rw [hrange]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hKnKt z h2⟩, h2⟩
  have h1 := hsn.1
  rw [hyO, (funext hn1 : C.kummerRoots = chartBoundaryFin C), hSn] at h1
  exact h1

end Foliation.AllRanks.Local.Slicing
