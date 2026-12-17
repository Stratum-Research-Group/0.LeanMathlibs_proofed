import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RelativeSpanStrata
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BoundaryIdealCoherence
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem ord_boundaryMonoid_mul_div_and_ord_unit_mul : ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (π : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IsChartPoint ξ → IsBoundaryComponent π ξ →
    (∀ m ∈ boundaryMonoid π ξ, ∀ m' ∈ boundaryMonoid π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ IsUnitIn ξ m)) ∧
    ∀ u, IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x :=
  fun K _ _ _ π ξ hp hc => ord_mul_div_on_boundaryMonoid (k := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K π ξ hp hc

theorem components_finite_of_isGoodChartSpace : ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IsGoodChartSpace p F D V →
    ∀ R ∈ V, (components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R).Finite := by
  intro K _ _ _ F nD D V h R hR
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hK := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.krullDomainProperty.{u} p
  have hV := h.2.2.1
  have hπ := isCoherentIdeal_boundaryIdealWithDivisors h
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, _, hSA, ⟨f, hfS, hf0⟩, hgen⟩ := hπ A hA hAV
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  refine (hK.fin (hB.chart hA).1 (hSA hfS) hf0).subset ?_
  rintro ξ ⟨hξV, hRξ, hc⟩
  have hξA : ξ ∈ spec A := hVr.chart_mem hV hAV hξV (hAR.trans hRξ)
  refine ⟨hξA, isDiscreteValuationRing_of_isBoundaryComponent hB hK ⟨A, hA, hξA⟩ hc, fun hu => ?_⟩
  have : f ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D ξ := by rw [hgen ξ hξA]; exact subset_spanIn _ _ hfS
  exact (subset_nonUnitsIn_of_isBoundaryComponent hc this).2 hu

theorem div_mem_iff_forall_ord_le : ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IsGoodChartSpace p F D V →
    ∀ R ∈ V, ∀ m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∀ m' ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R,
        ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ m ≤ ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ m') := by
  intro K _ _ _ F nD D V h R hR m hm m' hm'
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hK := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.krullDomainProperty.{u} p
  have hV := h.2.2.1
  have hπ := isCoherentIdeal_boundaryIdealWithDivisors h
  set bd := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D with hbd
  have key : ∀ ξ ∈ components V bd R, ∃ g, IsMonomialGenerator bd ξ g ∧
      IsUnitIn ξ (m' / m / g ^ (ord bd ξ m' - ord bd ξ m)) := by
    rintro ξ ⟨hξV, hRξ, hc⟩
    obtain ⟨g, hg⟩ := exists_isMonomialGenerator hc
    obtain ⟨n, hn, hon⟩ := exists_ord_eq_of_mem_boundaryMonoid hg (mem_boundaryMonoid_of_le hI hV hπ hR hξV hRξ hm)
    obtain ⟨n', hn', hon'⟩ := exists_ord_eq_of_mem_boundaryMonoid hg (mem_boundaryMonoid_of_le hI hV hπ hR hξV hRξ hm')
    refine ⟨g, hg, ?_⟩
    rw [hon, hon']
    have h0 := ne_zero_of_isMonomialGenerator hg
    have : m' / m / g ^ ((n' : ℤ) - n) = (m' / g ^ n') / (m / g ^ n) := by
      rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast]; field_simp
    rw [this]; exact isUnitIn_div hn' hn
  constructor
  · intro hx ξ hξ
    obtain ⟨g, hg, hu⟩ := key ξ hξ
    have := nonneg_of_isUnitIn_div_zpow hg (hξ.2.1 hx) hu
    omega
  · intro hall
    have hpt := isChartPoint_of_mem hVr hV hR
    refine (hK.mem hpt).2 fun ξ hξ hdvr => ?_
    obtain ⟨hξV, hRξ⟩ := (hVr.gen hV hR).1 hξ
    by_cases hc : bd ξ ⊆ nonUnitsIn ξ
    · have hcomp : IsBoundaryComponent bd ξ := isBoundaryComponent_of_isDiscreteValuationRing (isLogRegular_boundaryIdealWithDivisors h hξV) hc
      have hξc : ξ ∈ components V bd R := ⟨hξV, hRξ, hcomp⟩
      obtain ⟨g, hg, hu⟩ := key ξ hξc
      have hj := hall ξ hξc
      obtain ⟨j, hj'⟩ : ∃ j : ℕ, ord bd ξ m' - ord bd ξ m = j :=
        ⟨(ord bd ξ m' - ord bd ξ m).toNat, by omega⟩
      rw [hj', zpow_natCast] at hu
      have : m' / m = m' / m / g ^ j * g ^ j := by
        have h0 := ne_zero_of_isMonomialGenerator hg
        field_simp
      rw [this]; exact mul_mem hu.1 (pow_mem hg.1.1 j)
    · obtain ⟨f, hf, hfn⟩ := Set.not_subset.1 hc
      have hfξ : f ∈ ξ := ((hI.at_pt (isOpenSubspace_self hVr hV) hπ hξV).1 hf)
      have hfu : IsUnitIn ξ f := by
        by_contra hnu; exact hfn ⟨hfξ, hnu⟩
      have hmξ := mem_boundaryMonoid_of_le hI hV hπ hR hξV hRξ hm
      have hmξ' := mem_boundaryMonoid_of_le hI hV hπ hR hξV hRξ hm'
      exact (isUnitIn_div (LocalToricChart.isUnitIn_of_mem_radicalIn hmξ'.1 (hmξ'.2.2 hf) hfu) (LocalToricChart.isUnitIn_of_mem_radicalIn hmξ.1 (hmξ.2.2 hf) hfu)).1

theorem strata_finite_of_isGoodChartSpace : ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IsGoodChartSpace p F D V →
    (strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)).Finite := by
  intro K _ _ _ F nD D V h
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hK := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.krullDomainProperty.{u} p
  have hVv := h.2.2.1
  have hπ := isCoherentIdeal_boundaryIdealWithDivisors h
  have key : ∀ R : V, ∃ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R.1 ∈ spec A ∧ spec A ⊆ V ∧
      {η | η ∈ spec A ∧ IsStratum (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η}.Finite := by
    rintro ⟨R, hR⟩
    obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hVv hR
    exact ⟨A, hA, hRA, hAV, setOf_isStratum_mem_spec_finite hB hVr hI hK hVv hπ hA hAV⟩
  choose Af hAf using key
  obtain ⟨s, hs, hcov⟩ := hVr.subcover (fun i : V => spec (Af i)) hVv
    (fun i => ⟨fun R hR => (hAf i).2.2.1 hR, fun R hR => ⟨Af i, (hAf i).1, hR, subset_rfl⟩⟩)
  refine (hs.biUnion fun i _ => (hAf i).2.2.2).subset ?_
  rintro η ⟨hηV, hst⟩
  have h1 : η ∈ ⋃ i : V, spec (Af i) := Set.mem_iUnion.mpr ⟨⟨η, hηV⟩, (hAf _).2.1⟩
  rw [hcov] at h1
  simp only [Set.mem_iUnion] at h1 ⊢
  obtain ⟨i, hi, hηi⟩ := h1
  exact ⟨i, hi, hηi, hst⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
