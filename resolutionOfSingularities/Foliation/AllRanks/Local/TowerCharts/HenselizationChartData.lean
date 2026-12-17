import Foliation.AllRanks.Local.TowerCharts.RationalChartHensHyp
import Foliation.AllRanks.Local.TowerCharts.FactorialChartRing

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts TowerCharts IsLocalRing

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

def coordIndexEquiv : Fin (C.r + (D.numBoundary + C.c)) ≃ (Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

def coordinateOfIndex (j : Fin (C.r + (D.numBoundary + C.c))) : E := ((C.vars (coordIndexEquiv C j) : C.R) : E)

theorem range_coordinateOfIndex : Set.range (coordinateOfIndex C) = Set.range (fun v => ((C.vars v : C.R) : E)) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨v, rfl⟩; exact ⟨(coordIndexEquiv C).symm v, by simp [coordinateOfIndex]⟩

theorem maximalIdealSet_eq_maximalIdealSet : C.maximalIdealSet = maximalIdealSet C.R := rfl

theorem exists_coeffField_eq_adjoin_tt (hCh : C.IsChart) :
    ∃ s : Finset E, C.κ = IntermediateField.adjoin k ((s : Set E) ∪ Set.range C.transcendenceBasis) := by
  classical
  obtain ⟨h, hfd⟩ := hCh.κ_fin
  let L := IntermediateField.extendScalars h
  have : Module.Free (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) L := Module.Free.of_divisionRing _ _
  let b := Module.finBasis (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) L
  refine ⟨Finset.univ.image (fun i => ((b i : L) : E)), le_antisymm ?_ ?_⟩
  · intro x hx
    have hxL : x ∈ L := hx
    have hsum := b.sum_repr ⟨x, hxL⟩
    have hxe : x = ∑ i, ((b.repr ⟨x, hxL⟩ i : IntermediateField.adjoin k (Set.range C.transcendenceBasis)) : E) *
        ((b i : L) : E) := by
      show ((⟨x, hxL⟩ : L) : E) = _
      conv_lhs => rw [← hsum]
      simp [Algebra.smul_def]
    rw [hxe]
    refine IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _ ?_ ?_
    · have hc : ((b.repr ⟨x, hxL⟩ i : IntermediateField.adjoin k (Set.range C.transcendenceBasis)) : E) ∈
          IntermediateField.adjoin k (Set.range C.transcendenceBasis) := (b.repr ⟨x, hxL⟩ i).2
      exact (IntermediateField.adjoin.mono k _ _ Set.subset_union_right) hc
    · exact IntermediateField.subset_adjoin k _ (Or.inl (by simp))
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨j, rfl⟩)
    · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (b i).2
    · exact hCh.transcendenceBasis_mem j

theorem isIntegral_adjoin_tt_of_mem_coeffField (hCh : C.IsChart) : ∀ x ∈ C.κ, IsIntegral (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) x := by
  obtain ⟨h, hfd⟩ := hCh.κ_fin
  intro x hx
  have hxL : x ∈ IntermediateField.extendScalars h := hx
  exact (IsIntegral.of_finite _ (⟨x, hxL⟩ : IntermediateField.extendScalars h)).map
    (IntermediateField.extendScalars h).val

theorem exists_Ktil_eq_adjoin_finset {n ρ : ℕ} (hV : D.IsValidWithoutGoodOrDensity n ρ) (hA : C.MonomialCondition) (hB : C.CoordinateCondition) :
    ∃ s : Finset E, C.chartGaloisExtension.restrictScalars k = IntermediateField.adjoin k (s : Set E) := by
  classical
  obtain ⟨t, ht⟩ := hV.K_fg
  set G := {z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (fun i => ((C.monomialParam i : C.R) : E)) ∪ Set.range D.n ∪ C.rootSet
  have hG : G.Finite := ktil_generators_finite hA hB
  refine ⟨t ∪ hG.toFinset, le_antisymm ?_ ?_⟩
  · have hKle : D.K ≤ IntermediateField.adjoin k ((↑(t ∪ hG.toFinset) : Set E)) := by
      rw [← ht]
      exact IntermediateField.adjoin.mono k _ _ (by simp)
    intro x hx
    have hx' : x ∈ C.chartGaloisExtension := hx
    have hle : C.chartGaloisExtension ≤ IntermediateField.extendScalars hKle := by
      unfold RationalChart.chartGaloisExtension
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      show z ∈ IntermediateField.adjoin k _
      exact IntermediateField.subset_adjoin k _ (by rw [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr hz)
    exact hle hx'
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hG.mem_toFinset] at hz
    rcases hz with hz | hz
    · have : z ∈ D.K := by rw [← ht]; exact IntermediateField.subset_adjoin k _ hz
      exact mem_Ktil_of_mem_K this
    · show z ∈ C.chartGaloisExtension
      exact IntermediateField.subset_adjoin _ _ hz

theorem mem_Ktil_of_aeval_minpoly_eq_zero {n ρ : ℕ} (hV : D.IsValidWithoutGoodOrDensity n ρ) (hA : C.MonomialCondition) (hB : C.CoordinateCondition) (hS4 : C.ContainsRootsOfUnity) :
    ∀ x ∈ C.chartGaloisExtension.restrictScalars k, ∀ y : E, Polynomial.aeval y (minpoly D.K x) = 0 →
      y ∈ C.chartGaloisExtension.restrictScalars k := by
  intro x hx y hy
  have hN := ktil_normal hV hA hB hS4
  have hx' : x ∈ C.chartGaloisExtension := hx
  have hsp := hN.splits ⟨x, hx'⟩
  rw [IntermediateField.minpoly_eq] at hsp
  have hint : IsIntegral D.K x := (hV.isAlgebraic.isAlgebraic x).isIntegral
  have hne : (Polynomial.map (algebraMap D.K C.chartGaloisExtension) (minpoly D.K x)) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hroot : (Polynomial.map (algebraMap C.chartGaloisExtension E) (Polynomial.map (algebraMap D.K C.chartGaloisExtension) (minpoly D.K x))).IsRoot y := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hy
  obtain ⟨y', hy'⟩ := hsp.mem_range_of_isRoot hne hroot
  rw [← hy']
  exact y'.2

theorem isHenselizationChartData_of_rationalChartSetting [CharZero k] {n ρ : ℕ} (hC : RationalChartSetting n ρ D C) :
    GradedData.IsRationalTypeChart D.K C.transcendenceBasis C.κ (coordinateOfIndex C) C.maximalIdealSet C.R (C.chartGaloisExtension.restrictScalars k) := by
  obtain ⟨hV, -, hR⟩ := hC
  have hR' := hR
  obtain ⟨hCh, hA, hB, hQ, hS4⟩ := hR'
  refine ⟨hCh.transcendenceBasis_algebraicIndependent, IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hCh.transcendenceBasis_mem),
    isIntegral_adjoin_tt_of_mem_coeffField C hCh, exists_coeffField_eq_adjoin_tt C hCh, ?_, ?_, ?_, ?_, ?_, exists_Ktil_eq_adjoin_finset C hV hA hB, mem_Ktil_of_aeval_minpoly_eq_zero C hV hA hB hS4,
    fun j => tt_mem_Ktil hV hR j, fun j => vars_mem_Ktil hA hB _, exists_div_R_of_mem_chartGaloisExtension hV hCh hA hB hS4⟩
  · exact (Slicing.algebraicIndependent_vars_of_isHenselizationAtOrigin hCh.isHenselizationAtOrigin).comp (coordIndexEquiv C) (coordIndexEquiv C).injective
  · exact mem_maximalIdealSet_adjoin_iff hCh.isHenselizationAtOrigin (range_coordinateOfIndex C)
  · exact isHenselizationAt_of_isHenselizationAtOrigin hCh.isHenselizationAtOrigin (range_coordinateOfIndex C)
  · intro x hx
    exact mem_Ktil_of_mem_K hx
  · intro x _
    exact (hV.isAlgebraic.isAlgebraic x).isIntegral

end Chart

end Foliation.AllRanks.Local.TowerCharts
