import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PolynomialExtensionIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormalizeIntegral
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace TraceNonUnitsIdeal

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def traceNonUnitsIdeal {A' : Subalgebra k K} {p' : Ideal A'} (hp' : p'.IsPrime) {B : Subalgebra k K} (hB : B ≤ localizationAt A' p') :
    Ideal B := (LiftConstOnBlowupTransfer.nonUnitsIdeal hp').comap (Subalgebra.inclusion hB)

theorem mem_traceNonUnitsIdeal_iff {A' : Subalgebra k K} {p' : Ideal A'} (hp' : p'.IsPrime) {B : Subalgebra k K}
    (hB : B ≤ localizationAt A' p') (b : B) : b ∈ traceNonUnitsIdeal hp' hB ↔ (b : K) ∈ nonUnitsIn (localizationAt A' p') := Iff.rfl

theorem traceNonUnitsIdeal_isPrime {A' : Subalgebra k K} {p' : Ideal A'} (hp' : p'.IsPrime) {B : Subalgebra k K}
    (hB : B ≤ localizationAt A' p') : (traceNonUnitsIdeal hp' hB).IsPrime := by
  have := LiftConstOnBlowupTransfer.nonUnitsIdeal_isPrime hp'
  exact Ideal.comap_isPrime _ _

theorem isUnitIn_of_not_mem_traceNonUnitsIdeal {A' : Subalgebra k K} {p' : Ideal A'} (hp' : p'.IsPrime) {B : Subalgebra k K}
    (hB : B ≤ localizationAt A' p') {b : B} (hb : b ∉ traceNonUnitsIdeal hp' hB) : IsUnitIn (localizationAt A' p') (b : K) :=
  LiftConstOnBlowupTransfer.isUnitIn_of_not_mem_nonUnitsIn (hB b.2) hb

theorem localizationAt_traceNonUnitsIdeal_le {A' : Subalgebra k K} {p' : Ideal A'} (hp' : p'.IsPrime) {B : Subalgebra k K}
    (hB : B ≤ localizationAt A' p') : localizationAt B (traceNonUnitsIdeal hp' hB) ≤ localizationAt A' p' := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hB hx
  · exact (isUnitIn_of_not_mem_traceNonUnitsIdeal hp' hB hb).2.2

theorem inv_mem_localizationAt_traceNonUnitsIdeal_of_inv_mem {A' : Subalgebra k K} {p' : Ideal A'} (hp' : p'.IsPrime) {B : Subalgebra k K}
    (hB : B ≤ localizationAt A' p') {y : K} (hy : y ∈ localizationAt B (traceNonUnitsIdeal hp' hB)) (hy' : y⁻¹ ∈ localizationAt A' p') :
    y⁻¹ ∈ localizationAt B (traceNonUnitsIdeal hp' hB) := by
  have hQ := traceNonUnitsIdeal_isPrime hp' hB
  by_cases y0 : y = 0
  · rw [y0, inv_zero]; exact zero_mem _
  obtain ⟨a, b, hb, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hQ).1 hy
  have hb0 : (b : K) ≠ 0 := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.coe_ne_zero_of_notMem hb
  have hyU : IsUnitIn (localizationAt A' p') ((a : K) / b) := ⟨localizationAt_traceNonUnitsIdeal_le hp' hB hy, y0, hy'⟩
  have haU : IsUnitIn (localizationAt A' p') (a : K) := by
    have := LiftConstOnBlowupTransfer.isUnitIn_mul hyU (isUnitIn_of_not_mem_traceNonUnitsIdeal hp' hB hb)
    rwa [div_mul_cancel₀ _ hb0] at this
  have ha : a ∉ traceNonUnitsIdeal hp' hB := fun h => h.2 haU
  rw [inv_div]
  exact (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hQ).2 ⟨b, a, ha, rfl⟩

theorem localizationAt_le_localizationAt_traceNonUnitsIdeal {A' : Subalgebra k K} {p' : Ideal A'} (hp' : p'.IsPrime) {B : Subalgebra k K}
    (hB : B ≤ localizationAt A' p') {C : Subalgebra k K} {q : Ideal C} (hC : C ≤ localizationAt B (traceNonUnitsIdeal hp' hB))
    (hCR : localizationAt C q ≤ localizationAt A' p') : localizationAt C q ≤ localizationAt B (traceNonUnitsIdeal hp' hB) := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨c, hc, rfl⟩)
  · exact hC hx
  · exact inv_mem_localizationAt_traceNonUnitsIdeal_of_inv_mem hp' hB (hC c.2) (hCR (Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩)))

theorem normalization_le_of_integrallyClosed {X L : Subalgebra k K} (hXL : X ≤ L) (hL : ∀ x : K, IsIntegral L x → x ∈ L) :
    normalization X ≤ L :=
  Algebra.adjoin_le fun x hx => hL x (LiftConstOnBlowupTransfer.isIntegral_of_le hXL hx)

end TraceNonUnitsIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
