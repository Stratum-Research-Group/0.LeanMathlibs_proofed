import Foliation.AllRanks.Local.TowerCharts.HenselizationChartData
import Foliation.AllRanks.Local.GradedData.FiniteOrderAutomorphismParameters
import Foliation.AllRanks.Local.IndEtale.IndEtaleCancellationSubalgebras

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts TowerCharts IsLocalRing

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

theorem Ploc_eq_rationalChart_polynomialLocalRing : GradedData.polynomialLocalization (k := k) C.transcendenceBasis (coordinateOfIndex C) C.maximalIdealSet = C.polynomialLocalRing := by
  unfold GradedData.polynomialLocalization RationalChart.polynomialLocalRing
  rw [restrictScalars_adjoin_eq_adjoin_union, range_coordinateOfIndex]
  rfl

theorem polynomialIntegralClosure_eq_integralClosure_inf : GradedData.polynomialIntegralClosure C.polynomialLocalRing (C.chartGaloisExtension.restrictScalars k) =
    (integralClosure C.polynomialLocalRing E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra := by
  ext x
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem rationalChart_isLocalHom_S_R :
    letI := (Subalgebra.inclusion (S_le_R (C := C))).toRingHom.toAlgebra
    IsLocalHom (algebraMap C.S C.R) := by
  let _ := (Subalgebra.inclusion (S_le_R (C := C))).toRingHom.toAlgebra
  refine ⟨fun a ha => ?_⟩
  have e : (⟨(a : E), a.2.1⟩ : C.R) = algebraMap C.S C.R a := rfl
  rw [← e] at ha
  exact (isUnit_S_iff_isUnit_R a.2).2 ha

theorem integralPartEtaleRegular_of_indEtaleStructure [CharZero k] {n ρ : ℕ} (hL2 : GradedData.RationalChartIndEtaleOverPolynomial.{u}) (hC : RationalChartSetting n ρ D C) : IntegralPartEtaleRegular D C := by
  have hG := isHenselizationChartData_of_rationalChartSetting C hC
  obtain ⟨hV, -, hR⟩ := hC
  have hR' := hR
  obtain ⟨hCh, hA, hB, hQ, hS4⟩ := hR'
  obtain ⟨h1, -, h3, h4, h5, -, h7, h8, -⟩ := hL2 k E D.K _ _ C.transcendenceBasis C.κ (coordinateOfIndex C) C.maximalIdealSet C.R _ hG
  rw [Ploc_eq_rationalChart_polynomialLocalRing] at h1 h3 h4
  have hSint : GradedData.chartRingInterField C.R (C.chartGaloisExtension.restrictScalars k) = C.S := rfl
  rw [hSint] at h3 h4 h5 h7 h8
  have := isIntegrallyClosed_S hV hR
  have := isLocalRing_S hCh.isHenselizationAtOrigin
  obtain ⟨hPS, hPSe⟩ := h4
  refine ⟨?_, ⟨hPS, hPSe⟩, ?_, ?_, ?_⟩
  ·
    rw [h3, polynomialIntegralClosure_eq_integralClosure_inf, Set.ofPred_mem_eq]
    rfl
  ·
    refine ⟨h5, fun v => ⟨((C.vars v : C.R) : E), vars_mem_S hA hB v⟩, fun v => rfl, ?_⟩
    ext x
    have hset : {y : C.S | ∃ j, (y : E) = coordinateOfIndex C j} =
        Set.range (fun v => (⟨((C.vars v : C.R) : E), vars_mem_S hA hB v⟩ : C.S)) := by
      ext y
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨coordIndexEquiv C j, Subtype.ext hj.symm⟩
      · rintro ⟨v, rfl⟩
        exact ⟨(coordIndexEquiv C).symm v, by simp [coordinateOfIndex]⟩
    rw [← hset, h7 x]
    exact GradedData.isNonunitIn_iff_mem_maximalIdeal C.S x
  ·
    have hPR : Slicing.IsLocalIndEtaleOver C.polynomialLocalRing C.R := h1
    exact IndEtale.indEtale_cancellation_isLocalIndEtaleOver hPS (S_le_R (C := C)) hPR (rationalChart_isLocalHom_S_R C)
  ·
    intro z hz
    have hz' := hz
    obtain ⟨hzR, -⟩ := hz'
    have hmem := (h8 ⟨z, hzR⟩).2 hz
    obtain ⟨t, f, g, hsum⟩ := Submodule.mem_span_set'.1 hmem
    refine ⟨t, fun i => ((g i : C.R) : E), fun i => ((f i : C.R) : E), fun i => ?_, fun i => (f i).2, ?_⟩
    · obtain ⟨s, hs, he, hsm⟩ := (g i).2
      show ((g i : C.R) : E) ∈ C.S ∧ ((g i : C.R) : E) ∈ C.maximalIdealSet
      rw [he]; exact ⟨hs, hsm⟩
    · have := congrArg (fun w : C.R => (w : E)) hsum
      simp only [smul_eq_mul] at this
      rw [← this]
      simp [mul_comm]

end Chart

theorem rationalChartLocalStructure_of_indEtaleStructure (hL2 : GradedData.RationalChartIndEtaleOverPolynomial.{u}) : IntegralPartEtaleRegularHolds.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ C hC => integralPartEtaleRegular_of_indEtaleStructure C hL2 hC

theorem rationalChartLocalStructure_of_indEtaleStructure_of_setup (hL2 : GradedData.RationalChartIndEtaleOverPolynomial.{u}) : IntegralPartEtaleRegularHoldsDense.{u} := integralPartEtaleRegularHoldsDense_of_holds (rationalChartLocalStructure_of_indEtaleStructure hL2)

end Foliation.AllRanks.Local.TowerCharts
