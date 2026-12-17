import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DualMonomialsOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DualMonomials

def ChartPrimeMonomialsCutBoundary (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
  (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (V : PointSpace k K) (A : Subalgebra k K) (p : ℕ) {r : ℕ}
  (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → IsNormalVariety V → spec A ⊆ V → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β →
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) →
    ∃ (n : ℕ) (t : Fin n → Fin r → ℤ), (∀ i, t i ∈ Q) ∧ (∀ i, IsPrimeElementIn u (unitMonomial e (t i))) ∧
      radicalIn u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u) = radicalIn u {unitMonomial e (∑ i, t i)}

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem hasDualMonomialsOverCenter_of_chartPrimeMonomialsCutBoundary (hP : ChartPrimeMonomialsCutBoundary (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) : HasDualMonomialsOverCenter.{u} p := by
  intro K _ _ _ F nD D V h R hR u hu hle h1R h1u
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hK := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.krullDomainProperty.{u} p
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hV := h.2.2.1
  have hbd := BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors h
  obtain ⟨A, r, Q, e, α, β, hA, hRA, hAV, ⟨T⟩, hb, hnu, hcs⟩ := exists_centered_chart_inside p K F D V h R hR h1R
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have huA : u ∈ spec A := hVr.chart_mem hV hAV hu (hAR.trans hle)
  have hαu : IsUnitIn u (unitMonomial e α) := by
    have h1u' := h1u
    rw [(hb u huA).1] at h1u'
    obtain ⟨c, hc, e1⟩ := mem_spanIn_singleton.1 h1u'
    exact ⟨MonomialValuationExistence.unitMonomial_mem_of_mem_spec T huA T.αmem, unitMonomial_ne_zero e α,
      by rw [← eq_inv_of_mul_eq_one_left e1.symm]; exact hc⟩
  have hU : ∀ R0 ∈ spec A, IsUnitIn R0 (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R0 :=
    fun R0 hR0 hu0 =>
    isSncWithDivisors_of_one_mem_pullback h (hAV hR0) (by
      rw [(hb R0 hR0).1]
      exact mem_spanIn_singleton.2 ⟨(unitMonomial e α)⁻¹, hu0.2.2, by rw [inv_mul_cancel₀ hu0.2.1]⟩)
  obtain ⟨n, t, ht, hpr, hrad⟩ := hP K (pullback F.X F.π) D V A p Q e α β Fact.out (MonomialIntegralClosure.not_isUnit_natCast_residueChar p)
    hV hAV T hb hU R hRA hnu hcs u huA hle hαu
  obtain ⟨C, hCs⟩ := (isSncWithDivisors_of_one_mem_pullback h hu h1u).1
  have : IsRegularLocalRing u := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.isRegularLocalRingOfSnc p K _ u (isChartPoint_of_mem hVr hV hu) ⟨C, hCs⟩
  have hbR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hbd hR).1
  refine hasDualMonomialsAt_of_isPrimeElementIn hB hVr hI hK hV hbd hR hu hle (fun i => unitMonomial e (t i))
    (fun i => unitMonomial_mem_boundaryMonoid_of_isBoundaryCompatibleChart T hb hRA (ht i) hbR) hpr ?_
  intro ξ hξ
  by_contra hall
  push Not at hall
  have hui : ∀ i, IsUnitIn ξ (unitMonomial e (t i)) := fun i => by
    by_contra hn
    exact hall i ⟨hξ.2.1 (MonomialValuationExistence.unitMonomial_mem_of_mem_spec T huA (ht i)), hn⟩
  have hsum : unitMonomial e (∑ i, t i) = ∏ i, unitMonomial e (t i) :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.monomial_sum e Finset.univ t
  have hUs : IsUnitIn ξ (unitMonomial e (∑ i, t i)) := by
    rw [hsum]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.isUnitIn_prod _ _ fun i _ => hui i
  have hmem : unitMonomial e (∑ i, t i) ∈ radicalIn u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D u) := by
    rw [hrad]
    exact subset_radicalIn (Set.singleton_subset_iff.2
      (MonomialValuationExistence.unitMonomial_mem_of_mem_spec T huA (AddSubmonoid.sum_mem _ fun i _ => ht i))) rfl
  obtain ⟨-, N, hN⟩ := hmem
  have h2 : unitMonomial e (∑ i, t i) ^ N ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D ξ := by
    rw [hI.gen hV hbd hu hξ.1 hξ.2.1]
    exact spanIn_subset_of_le hξ.2.1 _ hN
  exact (subset_nonUnitsIn_of_isBoundaryComponent hξ.2.2 h2).2 (isUnitIn_pow hUs N)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DualMonomials
