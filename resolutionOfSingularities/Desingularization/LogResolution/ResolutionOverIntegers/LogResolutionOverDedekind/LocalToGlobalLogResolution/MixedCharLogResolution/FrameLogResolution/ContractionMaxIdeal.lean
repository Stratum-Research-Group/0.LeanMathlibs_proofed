import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ProductSpanOverNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrimeElementIn
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryEquationNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryIdealNonUnits

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isNormalAffineChart_of_mem {X : PointSpace k K} (hX : IsNormalVariety X) {R0 : Subalgebra k K} (h : R0 ∈ X) :
    ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R0 ∈ spec A ∧ spec A ⊆ X := by
  obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hX
  rw [hXe] at h ⊢
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 h
  exact ⟨A, hch A hAs, hRA, Set.subset_biUnion_of_mem hAs⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((chartAxioms_of_isNoetherianRing k).spec_iff.1 h).2.1

theorem pullback_subset {X : PointSpace k K} (hX : IsNormalVariety X) {π : IdealSheaf k K} (hI : IsCoherentIdeal X π) (R : Subalgebra k K) :
    pullback X π R ⊆ R := by
  unfold pullback
  apply Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset
  rintro f ⟨R0, hR0, hdom, hf⟩
  obtain ⟨A, hA, hRA, hsub⟩ := exists_isNormalAffineChart_of_mem hX hR0
  obtain ⟨S, -, hSA, -, hS⟩ := hI A hA hsub
  rw [hS R0 hRA] at hf
  exact hdom.1 (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset (fun z hz => le_of_mem_spec hRA (hSA hz)) hf)

theorem boundaryIdealWithDivisors_subset_nonUnitsIn {m : ℕ} {π : IdealSheaf k K} {D : Fin m → Set (Subalgebra k K)} {R O : Subalgebra k K} (hRO : R ≤ O)
    (hval : IsValuationSubalgebra O) {i : Fin m} (hO : O ∈ D i) (hπR : π R ⊆ R) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ {x | x ∈ R ∧ x ∈ nonUnitsIn O} := by
  have hG : {f | ∃ a ∈ π R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R, f = a * b} ⊆ {x | x ∈ R ∧ x ∈ nonUnitsIn O} := by
    rintro f ⟨a, ha, b, hb, rfl⟩
    have hbO : b ∈ nonUnitsIn O := hb.2 O (Set.mem_iUnion.2 ⟨i, hO⟩) hRO
    refine ⟨R.mul_mem (hπR ha) hb.1, ?_⟩
    rw [mul_comm]
    exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback.mul_mem_nonUnitsIn hbO (hRO (hπR ha))
  intro x hx
  have hx' : x ∈ spanIn R {f | ∃ a ∈ π R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R, f = a * b} := hx
  exact ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset (fun z hz => (hG hz).1) hx',
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback.spanIn_subset_nonUnitsIn hRO hval (fun z hz => (hG hz).2) hx'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryIdealNonUnits

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryIdealNonUnits

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem contraction_maxIdeal_eq_span_monomial : ContractionMaxIdealEqSpanMonomial.{u} p := by
  intro K _ _ _ h _ R hRW hRO _ _ hsnc
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  obtain ⟨hvar, -, -, -, -, hiff⟩ := hM.var h.model
  obtain ⟨hOX, hdvr, h1O⟩ := ((h.dd.1 0).2) h.O h.hO
  have hOW : h.O ∈ h.Wa := ((hiff h.O).2 ⟨hOX, h1O⟩).1
  have hval : IsValuationSubalgebra h.O := hdvr.1
  have : IsNoetherianRing h.O := hdvr.2.1
  obtain ⟨A, hA, hRA, hsub⟩ := exists_isNormalAffineChart_of_mem hvar hRW
  have hOA := mem_spec_of_isValuationSubalgebra hvar hsub hOW hval (le_trans (le_of_mem_spec hRA) hRO)
  have hcen := exists_isUnitIn_mul_mem_of_mem_spec hOA (le_of_mem_spec hRA)
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  obtain ⟨⟨C, hC⟩, -⟩ := hsnc
  have hπR : pullback h.F.X h.F.π R ⊆ R := pullback_subset h.F.var h.F.idl R
  have hbd := boundaryIdealWithDivisors_subset_nonUnitsIn (D := h.D) hRO hval h.hO hπR
  obtain ⟨i, hi⟩ := exists_boundaryEquation_mem_nonUnitsIn hRO C hC (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback.spanIn_subset_nonUnitsIn hRO hval fun z hz => (hbd hz).2)
  have hx0 : C.boundaryEquation i ≠ 0 := (C.e i).ne_zero
  have hxR : C.boundaryEquation i ∈ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hC i
  have key : ∀ z, z ∈ R → z ∈ nonUnitsIn h.O → z ∈ spanIn R {C.boundaryEquation i} := fun z hz hzO =>
    mem_spanIn_singleton_of_mem_nonUnitsIn hRO hval hcen hi hx0 (isPrimeElementIn_boundaryEquation hpt C hC i) (boundaryEquation_mem_nonUnitsIn hpt C hC i) hz hzO
  refine ⟨C.boundaryEquation i, ⟨hxR, hx0, fun z hz => ⟨(hbd hz).1, 1, by rw [pow_one]; exact key z (hbd hz).1 (hbd hz).2⟩⟩,
    fun z => ⟨fun hz => key z hz.1 hz.2, fun hz => ⟨?_, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback.spanIn_subset_nonUnitsIn hRO hval (fun w hw => ?_) hz⟩⟩⟩
  · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
    exact R.mul_mem hr hxR
  · rw [Set.mem_singleton_iff.1 hw]
    exact hi

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
