import Foliation.AllRanks.Local.GradedData.ChartRingInterFieldProperties

universe u

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing Curves.LocalToGlobal GradedData Foliation.AllRanks.Local.GradedData

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E} {d N : ℕ} {t : Fin d → E}
  {κ' : IntermediateField k E} {z : Fin N → E} {Pm : Set E} {R : Subalgebra k E} {Kt : IntermediateField k E}

theorem ploc_subset_Kt (h : IsRationalTypeChart K t κ' z Pm R Kt) [IsLocalRing R]
    (hPm : ∀ r : R, r ∈ maximalIdeal R ↔ (r : E) ∈ Pm) :
    ∀ x ∈ polynomialLocalization (k := k) t z Pm, x ∈ Kt := by
  have hF0 : Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t ≤ Kt :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact h.2.2.2.2.2.2.2.2.2.2.2.1 j)
  have hQ0 : ∀ a ∈ Algebra.adjoin (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (Set.range z), a ∈ Kt := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.1 j
    | algebraMap r => exact hF0 r.2
    | add x y _ _ hx hy => exact Kt.add_mem hx hy
    | mul x y _ _ hx hy => exact Kt.mul_mem hx hy
  intro x hx
  obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_div_of_mem_localizationAt hPm (Foliation.AllRanks.Local.GradedData.rationalChart_baseAdjoin_le_ring hPm h) hx
  exact Kt.div_mem (hQ0 a ha) (hQ0 b hb)

end Foliation.AllRanks.Local.GradedData

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing Curves.LocalToGlobal GradedData Foliation.AllRanks.Local.GradedData

theorem henselianChartStructure : RationalChartIndEtaleOverPolynomial.{u} := by
  intro k E _ _ _ _ K d N t κ' z Pm R Kt h
  obtain ⟨hHLR, hPm⟩ := Foliation.AllRanks.Local.GradedData.rationalChart_isHenselianLocalAt h
  haveI : IsLocalRing R := hHLR.toIsLocalRing
  obtain ⟨hPR, hind, hRn⟩ := ploc_chartRing_localIndEtale_and_normal hPm h
  have h2 := isAlgebraic_Ploc_of_mem_Kt hPm h
  obtain ⟨iPl, iPn, iPnoe, iPreg⟩ := ploc_local_normal_noetherian_regular hPm h
  have hQ0R := Foliation.AllRanks.Local.GradedData.rationalChart_baseAdjoin_le_ring hPm h
  have h3 := Foliation.AllRanks.Local.GradedData.chartRingInterField_spec_of_localIndEtale hPm (polynomialLocalization (k := k) t z Pm) hPR z
    (fun j => le_localizationAt hPm _ (Foliation.AllRanks.Local.GradedData.apply_mem_restrictScalars_adjoin_range _ z j)) (Foliation.AllRanks.Local.GradedData.rationalChart_parameter_mem_Pm h) (Foliation.AllRanks.Local.GradedData.rationalChart_mem_span_parameters_of_mem_Pm hPm h)
    (fun _ hx hxP => inv_mem_localizationAt hPm hQ0R hx hxP) hind Kt (ploc_subset_Kt h hPm) h2
    h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨⟨hPR, hind⟩, h2, h3⟩

end Foliation.AllRanks.Local.GradedData
