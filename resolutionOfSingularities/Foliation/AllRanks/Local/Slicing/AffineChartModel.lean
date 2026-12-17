import Foliation.AllRanks.Local.Slicing.NormalizedBlowupPoints

universe u

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts Slicing IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnitIn_iff_isUnit' {R : Subalgebra k E} {z : E} (hz : z ∈ R) : IsUnitIn R z ↔ IsUnit (⟨z, hz⟩ : R) := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    exact ⟨⟨⟨z, hz⟩, ⟨z⁻¹, hinv⟩, Subtype.ext (by push_cast; exact mul_inv_cancel₀ h0),
      Subtype.ext (by push_cast; exact inv_mul_cancel₀ h0)⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have h1 : (z : E) * ((u⁻¹ : Units R) : R) = 1 := by
      have := congrArg (fun x : R => (x : E)) u.mul_inv
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
      rw [hu] at this
      exact this
    refine ⟨hz, fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact ((u⁻¹ : Units R) : R).2

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

open Statement.RationalCharts Slicing IsLocalRing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem affineChartModelExists_of_framelessAffineModel (hL1 : ∀ n ρ : ℕ, TowerCharts.ExistsChartWithoutFrameWithoutDensity.{u} n ρ) : AffineChartModelExists.{u} k Ω := by
  intro n ρ E _ _ D C X al cg p0 hS
  classical
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hv := hS.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity
  have hc := hL1 n ρ k Ω E D hv hS.standingConventions C hS.isOfRationalType (baseRingAsSubalgebra D) (pointOfBaseData hv) (isLinkedToModel_baseRingAsSubalgebra_pointOfBaseData hv)
  obtain ⟨W₁, ⟨J, hJ, rfl⟩, y₁, hy₁, hcent, hyS, JA, -, -, -, hnote⟩ := hc.blowup
  obtain ⟨A1K, hAA1, hch1, P, hP, hy1eq⟩ := exists_chart_localizationAt_of_mem_nbl (baseRingAsSubalgebra D) J y₁ (baseRingAsSubalgebra_isChart hv) hJ hy₁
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
  have hG1 : ∀ i, C.kummerRadicands i = chartBoundaryFin C i ^ C.chartRootOrder := by
    intro i
    induction i using Fin.addCases with
    | left i => simp [RationalChart.kummerRadicands, chartBoundaryFin, chartBoundary, RationalChart.boundary]
    | right i => simp [RationalChart.kummerRadicands, chartBoundaryFin, chartBoundary, RationalChart.boundary]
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

  let A1 : Subalgebra k E := Statement.mapToExtension D.K A1K
  have hA1y : ∀ x ∈ A1K, x ∈ y₁ := fun x hx => by
    rw [hy1eq]; exact Algebra.subset_adjoin (Or.inl hx)
  have hA1O : A1 ≤ chartIntersectBase C := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hz
    rw [← hyO]
    exact Subalgebra.mem_map.mpr ⟨x, hA1y x hx, rfl⟩
  have hA1R : A1 ≤ C.R := fun z hz => (hA1O hz).1
  let M : Ideal A1 := (maximalIdeal C.R).comap (Subalgebra.inclusion hA1R)
  have hMp : M.IsPrime := Ideal.comap_isPrime _ _
  have hMiff : ∀ a : A1, a ∈ M ↔ IsInMaximalIdeal C.R a := by
    intro a
    show Subalgebra.inclusion hA1R a ∈ maximalIdeal C.R ↔ _
    rw [mem_maximalIdeal, mem_nonunits_iff]
    unfold IsInMaximalIdeal
    rw [isUnitIn_iff_isUnit' (hA1R a.2)]
    exact ⟨fun h => ⟨hA1R a.2, h⟩, fun h => h.2⟩
  refine ⟨A1, ?_, ?_, ?_, hA1O, hch1.1.map _, ?_, ⟨M, hMp, hMiff, ?_⟩, ?_⟩
  · rw [← hSn]; exact hsn.2.2.2.1
  · have h := hsn.2.2.2.2
    rw [hyO] at h
    have e1 : C.kummerRadicands = fun i => chartBoundaryFin C i ^ C.chartRootOrder := funext hG1
    have e2 : C.kummerRoots = chartBoundaryFin C := funext hn1
    rw [e1, e2] at h
    exact h
  · intro a
    exact Subalgebra.mem_map.mpr ⟨⟨a, hv.A_subset_K a.2⟩, hAA1 a.2, rfl⟩
  · have hic : IsIntegrallyClosed A1K := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).chart hch1).2.2.1
    exact IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective A1K D.K.val D.K.val.injective).toRingEquiv
  · apply le_antisymm
    · intro z hz
      rw [← hyO] at hz
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hz
      rw [hy1eq] at hx
      obtain ⟨a, b, hb, rfl⟩ := TowerCharts.exists_div_of_mem_localizationAt hP hx
      have hb0 : (b : D.K) ≠ 0 := by
        intro h; apply hb
        have : b = 0 := Subtype.ext h
        rw [this]; exact P.zero_mem
      have hbinv : ((b : D.K)⁻¹) ∈ y₁ := by
        rw [hy1eq]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      have hbinvO : (((b : D.K)⁻¹ : D.K) : E) ∈ chartIntersectBase C := by
        rw [← hyO]; exact Subalgebra.mem_map.mpr ⟨_, hbinv, rfl⟩
      let a' : A1 := ⟨((a : D.K) : E), Subalgebra.mem_map.mpr ⟨a, a.2, rfl⟩⟩
      let b' : A1 := ⟨((b : D.K) : E), Subalgebra.mem_map.mpr ⟨b, b.2, rfl⟩⟩
      have hb' : b' ∉ M := by
        rw [hMiff]
        rintro ⟨-, hn⟩
        apply hn
        refine ⟨hA1R b'.2, fun h => hb0 (Subtype.ext h), ?_⟩
        rw [← IntermediateField.coe_inv]
        exact hbinvO.1
      refine (mem_localizationAt_iff A1 M hMp _).mpr ⟨a', b', hb', ?_⟩
      show D.K.val ((a : D.K) / (b : D.K)) = ((a : D.K) : E) / ((b : D.K) : E)
      exact IntermediateField.coe_div _ _ _
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨a, b, hb, rfl⟩
      have hbU : IsUnitIn C.R (b : E) := by
        by_contra h
        exact hb ((hMiff b).mpr ⟨hA1R b.2, h⟩)
      obtain ⟨-, hb0, hbinv⟩ := hbU
      have hbK : (b : E) ∈ D.K := (hA1O b.2).2
      refine ⟨?_, ?_⟩
      · rw [div_eq_mul_inv]; exact C.R.mul_mem (hA1R a.2) hbinv
      · exact D.K.div_mem (hA1O a.2).2 hbK
  · intro z hz
    rw [← hyO] at hz
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hz
    obtain ⟨f, hf, g, hg, hg0, rfl, hgm⟩ := hnote x hx
    refine ⟨⟨((f : D.K) : E), hf⟩, ⟨((g : D.K) : E), hg⟩, fun h => hg0 (Subtype.ext h), ?_, hgm⟩
    exact IntermediateField.coe_div _ _ _

end Foliation.AllRanks.Local.Slicing
