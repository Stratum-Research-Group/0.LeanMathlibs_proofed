import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DualMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrimeElementsIn
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceGenerization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrimeElementLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DualMonomials

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem eq_of_mem_spec_of_nonUnitsIn_iff {R ξ ξ' : Subalgebra k K} (hξ : ξ ∈ spec R) (hξ' : ξ' ∈ spec R)
    (h : ∀ z ∈ R, z ∈ nonUnitsIn ξ ↔ z ∈ nonUnitsIn ξ') : ξ = ξ' := by
  obtain ⟨P, hP, rfl⟩ := hξ
  obtain ⟨P', hP', rfl⟩ := hξ'
  have e : P = P' := by
    ext c
    rw [NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP, NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP']
    have h1 := h c c.2
    have hc : (c : K) ∈ localizationAt R P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt R P c.2
    have hc' : (c : K) ∈ localizationAt R P' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt R P' c.2
    constructor
    · intro hn; exact (h1.1 ⟨hc, hn⟩).2
    · intro hn; exact (h1.2 ⟨hc', hn⟩).2
  rw [e]

theorem mem_nonUnitsIn_iff_mem_spanIn_of_isPrimeElementIn [IsNoetherianRing k] {V : PointSpace k K} (hV : IsNormalVariety V) {R ξ : Subalgebra k K} (hR : R ∈ V)
    (hξV : ξ ∈ V) (hRξ : R ≤ ξ) [IsRegularLocalRing R] (hval : IsValuationSubalgebra ξ) [IsNoetherianRing ξ] (hnt : ∃ y : K, y ∉ ξ)
    {w : K} (hwR : w ∈ R) (hw0 : w ≠ 0) (hpr : IsPrimeElementIn R w) (hwξ : w ∈ nonUnitsIn ξ) :
    ∀ z, z ∈ R ∧ z ∈ nonUnitsIn ξ ↔ z ∈ spanIn R {w} := by
  obtain ⟨x, hxR, hx0, hxξ, hiff⟩ := exists_nonUnitsIn_inter_eq_spanIn_singleton hV hR hξV hval hnt hRξ
  obtain ⟨c, hcR, hc⟩ := mem_spanIn_singleton_iff.1 ((hiff w).1 ⟨hwR, hwξ⟩)
  have hcx : c * x ∈ spanIn R {w} := by rw [← hc]; exact mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, (one_mul w).symm⟩
  rcases hpr c x hcR hxR hcx with hcw | hxw
  · exfalso
    obtain ⟨d, hdR, hd⟩ := mem_spanIn_singleton_iff.1 hcw
    have hdx : d * x = 1 := by
      apply mul_left_cancel₀ hw0
      calc w * (d * x) = d * w * x := by ring
        _ = c * x := by rw [hd]
        _ = w := hc.symm
        _ = w * 1 := (mul_one w).symm
    apply hxξ.2
    refine ⟨hRξ hxR, hx0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left hdx]; exact hRξ hdR
  · obtain ⟨s, hs, hxs⟩ := mem_spanIn_singleton_iff.1 hxw
    intro z
    rw [hiff z]
    constructor
    · intro hz
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
      exact mem_spanIn_singleton_iff.2 ⟨r * s, R.mul_mem hr hs, by rw [hxs]; ring⟩
    · intro hz
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
      exact mem_spanIn_singleton_iff.2 ⟨r * c, R.mul_mem hr hcR, by rw [hc]; ring⟩

theorem ord_eq_one_of_generator_of_center (hB : ChartAxioms k) {π : IdealSheaf k K} {R ξ : Subalgebra k K} (hξR : ξ ∈ spec R) (hc : IsBoundaryComponent π ξ)
    {w : K} (hwm : w ∈ boundaryMonoid π ξ) (hwξ : w ∈ nonUnitsIn ξ) (hcen : ∀ z, z ∈ R ∧ z ∈ nonUnitsIn ξ ↔ z ∈ spanIn R {w}) :
    ord π ξ w = 1 := by
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator hc
  obtain ⟨n, hn, hon⟩ := exists_ord_eq_of_mem_boundaryMonoid hg hwm
  rw [hon]
  have hg0 := ne_zero_of_isMonomialGenerator hg
  have hn0 : n ≠ 0 := by
    rintro rfl; rw [pow_zero, div_one] at hn; exact hwξ.2 hn
  obtain ⟨-, -, hfr⟩ := hB.spec_iff.1 hξR
  obtain ⟨a, haR, b, hbR, hbu, hab⟩ := hfr g hg.1.1
  have hb0 := hbu.2.1
  have hga : a = g * b := by rw [hab]; field_simp
  have haξ : a ∈ nonUnitsIn ξ := by
    refine ⟨hga ▸ ξ.mul_mem hg.1.1 hbu.1, fun hau => hg.2.1 ?_⟩
    rw [hab]; exact isUnitIn_div hau hbu
  obtain ⟨c, hcR, hca⟩ := mem_spanIn_singleton_iff.1 ((hcen a).1 ⟨haR, haξ⟩)
  by_contra hne
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hbe : b = g * (c * (w / g ^ (m + 2)) * g ^ m) := by
    have e1 : c * w = g * b := by rw [← hca, hga]
    have : g * (c * (w / g ^ (m + 2)) * g ^ m) = c * w / g := by
      field_simp; ring
    rw [this, e1]; field_simp
  have hmem : c * (w / g ^ (m + 2)) * g ^ m ∈ ξ :=
    ξ.mul_mem (ξ.mul_mem ((hB.spec_iff.1 hξR).2.1 hcR) hn.1) (pow_mem hg.1.1 m)
  apply hg.2.1
  exact isUnitIn_left_of_isUnitIn_mul hg.1.1 hmem (hbe ▸ hbu)

theorem unitMonomial_mem_boundaryMonoid_of_isBoundaryCompatibleChart {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {A : Subalgebra k K} {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} {p : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β)
    (hb : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β) {R : Subalgebra k K} (hRA : R ∈ spec A) {q : Fin r → ℤ} (hq : q ∈ Q)
    (hbR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ R) : unitMonomial e q ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R := by
  refine ⟨MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hRA hq, by unfold unitMonomial; exact Units.ne_zero _, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R) := subset_radicalIn hbR hf
  rw [(hb R hRA).2] at hf'
  refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction.mem_radicalIn_singleton_trans hf' ?_
  obtain ⟨n, hn⟩ := T.βint.2 q hq
  refine ⟨MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hRA T.βint.1, n, mem_spanIn_singleton.2
    ⟨unitMonomial e (n • β - q), MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hRA hn, ?_⟩⟩
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_nsmul, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_add, sub_add_cancel]

theorem hasDualMonomialsAt_of_isPrimeElementIn [IsNoetherianRing k] (hB : ChartAxioms k) (hVr : VarietyProperties k) (hI : IdealSheafProperties k) (hK : KrullDomainProperty k) {V : PointSpace k K}
    {π : IdealSheaf k K} (hV : IsNormalVariety V) (hπ : IsCoherentIdeal V π) {R u : Subalgebra k K} (hR : R ∈ V) (hu : u ∈ V) (hle : R ≤ u)
    [IsRegularLocalRing u] {n : ℕ} (w : Fin n → K) (hwm : ∀ j, w j ∈ boundaryMonoid π R) (hwp : ∀ j, IsPrimeElementIn u (w j))
    (hcov : ∀ ξ ∈ components V π u, ∃ j, w j ∈ nonUnitsIn ξ) : HasDualMonomialsAt π V R u := by
  have comp_facts : ∀ ξ ∈ components V π u, IsValuationSubalgebra ξ ∧ IsNoetherianRing ξ ∧ (∃ y : K, y ∉ ξ) ∧ ξ ∈ spec u := by
    intro ξ hξ
    have hξpt := isChartPoint_of_mem hVr hV hξ.1
    have hdvr : IsDiscreteValuationRing ξ := isDiscreteValuationRing_of_isBoundaryComponent hB hK hξpt hξ.2.2
    refine ⟨hK.val (hB.pt hξpt).2.2.1 hdvr, inferInstance, ?_, (hVr.gen hV hu).2 ⟨hξ.1, hξ.2.1⟩⟩
    obtain ⟨g, hg⟩ := exists_isMonomialGenerator hξ.2.2
    exact ⟨g⁻¹, fun hgi => hg.2.1 ⟨hg.1.1, ne_zero_of_isMonomialGenerator hg, hgi⟩⟩
  have hwu : ∀ j, w j ∈ u := fun j => hle (hwm j).1
  have hw0 : ∀ j, w j ≠ 0 := fun j => (hwm j).2.1
  intro ξ hξ
  obtain ⟨hval, hnoe, hnt, hξu⟩ := comp_facts ξ hξ
  obtain ⟨j, hj⟩ := hcov ξ hξ
  have hcen := mem_nonUnitsIn_iff_mem_spanIn_of_isPrimeElementIn hV hu hξ.1 hξ.2.1 hval hnt (hwu j) (hw0 j) (hwp j) hj
  refine ⟨w j, hwm j, fun ξ' hξ' => ⟨fun he => ?_, fun hne => ?_⟩⟩
  · subst he
    exact ord_eq_one_of_generator_of_center hB hξu hξ.2.2 (mem_boundaryMonoid_of_le hI hV hπ hR hξ.1 (hle.trans hξ.2.1) (hwm j)) hj hcen
  · have hmξ' := mem_boundaryMonoid_of_le hI hV hπ hR hξ'.1 (hle.trans hξ'.2.1) (hwm j)
    refine ((ord_mul_div_on_boundaryMonoid K _ ξ' (isChartPoint_of_mem hVr hV hξ'.1) hξ'.2.2).1 _ hmξ' _ hmξ').2.2.2.2 ?_
    by_contra hnu
    obtain ⟨hval', hnoe', hnt', hξ'u⟩ := comp_facts ξ' hξ'
    have hcen' := mem_nonUnitsIn_iff_mem_spanIn_of_isPrimeElementIn hV hu hξ'.1 hξ'.2.1 hval' hnt' (hwu j) (hw0 j) (hwp j)
      ⟨hξ'.2.1 (hwu j), hnu⟩
    apply hne
    refine (eq_of_mem_spec_of_nonUnitsIn_iff hξu hξ'u fun z hz => ?_).symm
    constructor
    · intro hzn; exact ((hcen' z).2 ((hcen z).1 ⟨hz, hzn⟩)).2
    · intro hzn; exact ((hcen z).2 ((hcen' z).1 ⟨hz, hzn⟩)).2

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}

theorem monomial_eq_prod {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a = ∏ i, (e i : K) ^ a i := by
  show ((∏ i, e i ^ a i : Kˣ) : K) = _
  push_cast; rfl

theorem monomial_single {r : ℕ} (e : Fin r → Kˣ) (j : Fin r) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (Pi.single j 1) = (e j : K) := by
  rw [monomial_eq_prod, Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem hasDualMonomialsAt_of_le {π : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {R u : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hδ : HasDualMonomialsAt π V R R) (hle : R ≤ u) :
    HasDualMonomialsAt π V R u := by
  have sub : ∀ ξ ∈ components V π u, ξ ∈ components V π R := fun ξ hξ => ⟨hξ.1, hle.trans hξ.2.1, hξ.2.2⟩
  intro ξ hξ
  obtain ⟨m, hm, ho⟩ := hδ ξ (sub ξ hξ)
  exact ⟨m, hm, fun ξ' hξ' => ho ξ' (sub ξ' hξ')⟩

theorem isSncWithDivisors_of_one_mem_pullback (h : IsGoodChartSpace p F D V) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V)
    (h1 : (1 : K) ∈ pullback F.X F.π R) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R := by
  rcases (h.2.2.2.2 R hR).1.2 with ⟨-, hs⟩ | ⟨A, r, Q, e, α, β, -, hRA, -, hbdry, hα⟩
  · exact hs
  · exfalso
    rw [(hbdry R hRA).1] at h1
    obtain ⟨c, hc, e1⟩ := mem_spanIn_singleton.1 h1
    have hα0 : unitMonomial e α ≠ 0 := by intro h0; rw [h0, mul_zero] at e1; exact one_ne_zero e1
    exact hα.2 ⟨hα.1, hα0, by rw [← eq_inv_of_mul_eq_one_left e1.symm]; exact hc⟩

theorem hasDualMonomialsAt_self_of_one_mem_pullback (h : IsGoodChartSpace p F D V) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V)
    (h1 : (1 : K) ∈ pullback F.X F.π R) : HasDualMonomialsAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) V R R := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hK := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.krullDomainProperty.{u} p
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hV := h.2.2.1
  have hbd := BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors h
  have hpt : IsChartPoint R := isChartPoint_of_mem hVr hV hR
  have hbR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hbd hR).1
  obtain ⟨C, hCs⟩ := (isSncWithDivisors_of_one_mem_pullback h hR h1).1
  have : IsRegularLocalRing R := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.isRegularLocalRingOfSnc p K _ R hpt ⟨C, hCs⟩
  have hmon := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.monomialIdealIntersectColonPrime p K _ R C hpt hCs
  have hsing : ∀ j, Pi.single j 1 ∈ C.Q := fun j => (hCs _).2 fun i => by
    by_cases e : i = j
    · subst e; simp
    · simp [e]
  have hzm : ∀ j, (C.e j : K) ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := fun j => by
    rw [← monomial_single]; exact (monomial_mem_boundaryMonoid hbR C (hsing j)).1
  have hzR : ∀ j, (C.e j : K) ∈ R := fun j => (hzm j).1
  have hzp : ∀ j, IsPrimeElementIn R (C.e j : K) := by
    intro j a b ha hb hab
    have e : boundaryStratumIdeal R C.boundaryEquation {j} = spanIn R {(C.e j : K)} := by
      unfold boundaryStratumIdeal; rw [Set.image_singleton]; rfl
    have := (hmon.2.2 {j}).2 a ha b hb (e ▸ hab)
    rw [e] at this; exact this
  refine hasDualMonomialsAt_of_isPrimeElementIn hB hVr hI hK hV hbd hR hR le_rfl (fun j => (C.e j : K)) hzm hzp ?_
  intro ξ hξ
  by_contra hall
  push Not at hall
  have hu : ∀ j, IsUnitIn ξ (C.e j : K) := fun j => by
    by_contra hnu; exact hall j ⟨hξ.2.1 (hzR j), hnu⟩
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  have hma : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀ ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R) := by
    rw [hrad]; exact subset_radicalIn (Set.singleton_subset_iff.2 (C.mem a₀ ha₀)) rfl
  obtain ⟨-, n, hn⟩ := hma
  have h2 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀ ^ n ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D ξ := by
    rw [hI.gen hV hbd hR hξ.1 hξ.2.1]; exact spanIn_subset_of_le hξ.2.1 _ hn
  have h3 : IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀ ^ n) := by
    rw [monomial_eq_prod]
    exact isUnitIn_pow (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.isUnitIn_prod _ _ fun i _ => isUnitIn_zpow (hu i) _) n
  exact (subset_nonUnitsIn_of_isBoundaryComponent hξ.2.2 h2).2 h3

theorem hasDualMonomialsOffCenter : HasDualMonomialsOffCenter.{u} p := fun _ _ _ _ _ _ _ _ h _ hR _ _ hle h1 =>
  hasDualMonomialsAt_of_le (hasDualMonomialsAt_self_of_one_mem_pullback h hR h1) hle

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DualMonomials
