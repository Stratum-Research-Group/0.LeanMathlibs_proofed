import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryLogStratification
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpaceFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialValuation
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ExtensionByIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitMonomialArithmetic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DualMonomials

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

def HasDualMonomialsAt (π : IdealSheaf k K) (V : PointSpace k K) (R R' : Subalgebra k K) : Prop :=
  ∀ ξ ∈ components V π R', ∃ m ∈ boundaryMonoid π R, ∀ ξ' ∈ components V π R', (ξ' = ξ → ord π ξ' m = 1) ∧ (ξ' ≠ ξ → ord π ξ' m = 0)

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} {a b : K} (ha : a ∈ boundaryMonoid π R) (hb : b ∈ boundaryMonoid π R) :
    a * b ∈ boundaryMonoid π R := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := ha.2.2 hf
  obtain ⟨-, m, hm⟩ := hb.2.2 hf
  obtain ⟨r, hr, hr'⟩ := mem_spanIn_singleton.1 hn
  obtain ⟨s, hs, hs'⟩ := mem_spanIn_singleton.1 hm
  refine ⟨hfR, n + m, mem_spanIn_singleton.2 ⟨r * s, R.mul_mem hr hs, ?_⟩⟩
  rw [pow_add, hr', hs']; ring

theorem one_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ boundaryMonoid π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, mem_spanIn_singleton.2 ⟨f, hπ hf, by rw [pow_one, mul_one]⟩⟩⟩

variable (hI : IdealSheafProperties k) (hVr : VarietyProperties k) {V : PointSpace k K} {π : IdealSheaf k K} (hV : IsNormalVariety V) (hπ : IsCoherentIdeal V π)
  {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R')
include hI hVr hV hπ hR hR' hle

theorem mem_boundaryMonoid_of_mem_components {ξ : Subalgebra k K} (hξ : ξ ∈ components V π R') {m : K} (hm : m ∈ boundaryMonoid π R) : m ∈ boundaryMonoid π ξ :=
  mem_boundaryMonoid_of_le hI hV hπ hR hξ.1 (hle.trans hξ.2.1) hm

theorem ord_mul_of_mem_boundaryMonoid {ξ : Subalgebra k K} (hξ : ξ ∈ components V π R') {a b : K} (ha : a ∈ boundaryMonoid π R) (hb : b ∈ boundaryMonoid π R) :
    ord π ξ (a * b) = ord π ξ a + ord π ξ b :=
  ((ord_mul_div_on_boundaryMonoid K π ξ (isChartPoint_of_mem hVr hV hξ.1) hξ.2.2).1 a (mem_boundaryMonoid_of_mem_components hI hVr hV hπ hR hR' hle hξ ha) b
    (mem_boundaryMonoid_of_mem_components hI hVr hV hπ hR hR' hle hξ hb)).1

theorem ord_one_of_mem_components {ξ : Subalgebra k K} (hξ : ξ ∈ components V π R') : ord π ξ 1 = 0 := by
  have hπR : π R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1
  have h1 := mem_boundaryMonoid_of_mem_components hI hVr hV hπ hR hR' hle hξ (one_mem_boundaryMonoid hπR)
  exact ((ord_mul_div_on_boundaryMonoid K π ξ (isChartPoint_of_mem hVr hV hξ.1) hξ.2.2).1 1 h1 1 h1).2.2.2.2 (isUnitIn_one ξ)

theorem exists_mem_boundaryMonoid_ord_eq_single (hδ : HasDualMonomialsAt π V R R') {ξ : Subalgebra k K} (hξ : ξ ∈ components V π R') (n : ℕ) :
    ∃ m ∈ boundaryMonoid π R, ∀ ξ' ∈ components V π R', (ξ' = ξ → ord π ξ' m = n) ∧ (ξ' ≠ ξ → ord π ξ' m = 0) := by
  have hπR : π R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1
  induction n with
  | zero =>
    exact ⟨1, one_mem_boundaryMonoid hπR, fun ξ' hξ' => ⟨fun _ => by rw [ord_one_of_mem_components hI hVr hV hπ hR hR' hle hξ']; rfl,
      fun _ => ord_one_of_mem_components hI hVr hV hπ hR hR' hle hξ'⟩⟩
  | succ n ih =>
    obtain ⟨m, hm, hmo⟩ := ih
    obtain ⟨g, hg, hgo⟩ := hδ ξ hξ
    refine ⟨m * g, mul_mem_boundaryMonoid hm hg, fun ξ' hξ' => ⟨fun he => ?_, fun hne => ?_⟩⟩
    · rw [ord_mul_of_mem_boundaryMonoid hI hVr hV hπ hR hR' hle hξ' hm hg, (hmo ξ' hξ').1 he, (hgo ξ' hξ').1 he]; push_cast; ring
    · rw [ord_mul_of_mem_boundaryMonoid hI hVr hV hπ hR hR' hle hξ' hm hg, (hmo ξ' hξ').2 hne, (hgo ξ' hξ').2 hne]; rfl

theorem exists_mem_boundaryMonoid_ord_eq_indicator (hδ : HasDualMonomialsAt π V R R') (c : Subalgebra k K → ℕ) :
    ∀ s : Finset (Subalgebra k K), (∀ ξ ∈ s, ξ ∈ components V π R') →
      ∃ m ∈ boundaryMonoid π R, ∀ ξ' ∈ components V π R', (ξ' ∈ s → ord π ξ' m = c ξ') ∧ (ξ' ∉ s → ord π ξ' m = 0) := by
  classical
  have hπR : π R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, one_mem_boundaryMonoid hπR, fun ξ' hξ' => ⟨fun h => absurd h (Finset.notMem_empty _),
      fun _ => ord_one_of_mem_components hI hVr hV hπ hR hR' hle hξ'⟩⟩
  | insert a s ha ih =>
    intro hs
    obtain ⟨m, hm, hmo⟩ := ih (fun ξ hξ => hs ξ (Finset.mem_insert_of_mem hξ))
    obtain ⟨g, hg, hgo⟩ := exists_mem_boundaryMonoid_ord_eq_single hI hVr hV hπ hR hR' hle hδ (hs a (Finset.mem_insert_self a s)) (c a)
    refine ⟨m * g, mul_mem_boundaryMonoid hm hg, fun ξ' hξ' => ⟨fun hin => ?_, fun hout => ?_⟩⟩
    · rw [ord_mul_of_mem_boundaryMonoid hI hVr hV hπ hR hR' hle hξ' hm hg]
      rcases Finset.mem_insert.1 hin with he | hin'
      · subst he
        rw [(hmo ξ' hξ').2 ha, (hgo ξ' hξ').1 rfl, zero_add]
      · have hne : ξ' ≠ a := fun he => ha (he ▸ hin')
        rw [(hmo ξ' hξ').1 hin', (hgo ξ' hξ').2 hne, add_zero]
    · rw [ord_mul_of_mem_boundaryMonoid hI hVr hV hπ hR hR' hle hξ' hm hg]
      have hne : ξ' ≠ a := fun he => hout (he ▸ Finset.mem_insert_self a s)
      have hout' : ξ' ∉ s := fun h => hout (Finset.mem_insert_of_mem h)
      rw [(hmo ξ' hξ').2 hout', (hgo ξ' hξ').2 hne, add_zero]

theorem exists_isUnitIn_div_of_hasDualMonomialsAt (hfin : (components V π R').Finite)
    (hdiv : ∀ m ∈ boundaryMonoid π R', ∀ m' ∈ boundaryMonoid π R', (m' / m ∈ R' ↔ ∀ ξ ∈ components V π R', ord π ξ m ≤ ord π ξ m'))
    (hδ : HasDualMonomialsAt π V R R') {m' : K} (hm' : m' ∈ boundaryMonoid π R') : ∃ m ∈ boundaryMonoid π R, IsUnitIn R' (m' / m) := by
  obtain ⟨m, hm, hmo⟩ := exists_mem_boundaryMonoid_ord_eq_indicator hI hVr hV hπ hR hR' hle hδ (fun ξ => (ord π ξ m').toNat) hfin.toFinset
    (fun ξ hξ => hfin.mem_toFinset.1 hξ)
  have hord : ∀ ξ ∈ components V π R', ord π ξ m = ord π ξ m' := by
    intro ξ hξ
    rw [(hmo ξ hξ).1 (hfin.mem_toFinset.2 hξ)]
    have hm'ξ : m' ∈ boundaryMonoid π ξ := mem_boundaryMonoid_of_le hI hV hπ hR' hξ.1 hξ.2.1 hm'
    have h0 := ((ord_mul_div_on_boundaryMonoid K π ξ (isChartPoint_of_mem hVr hV hξ.1) hξ.2.2).1 m' hm'ξ m' hm'ξ).2.2.1
    exact Int.toNat_of_nonneg h0
  have hmR' : m ∈ boundaryMonoid π R' := mem_boundaryMonoid_of_le hI hV hπ hR hR' hle hm
  have h1 : m' / m ∈ R' := (hdiv m hmR' m' hm').2 fun ξ hξ => (hord ξ hξ).le
  have h2 : m / m' ∈ R' := (hdiv m' hm' m hmR').2 fun ξ hξ => (hord ξ hξ).ge
  exact ⟨m, hm, h1, div_ne_zero (ne_zero_of_mem_boundaryMonoid hm') (ne_zero_of_mem_boundaryMonoid hm), by rw [inv_div]; exact h2⟩

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}

theorem exists_isUnitIn_div_of_isGoodChartSpace (h : IsGoodChartSpace p F D V) {R R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') (hδ : HasDualMonomialsAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) V R R') {m' : K}
    (hm' : m' ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R') : ∃ m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, IsUnitIn R' (m' / m) :=
  exists_isUnitIn_div_of_hasDualMonomialsAt (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p) h.2.2.1 (BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors h)
    hR hR' hle (components_finite_of_isGoodChartSpace p K F D V h R' hR') (div_mem_iff_forall_ord_le p K F D V h R' hR') hδ hm'

theorem one_mem_pullback_of_le (h : IsGoodChartSpace p F D V) {R R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') (h1 : (1 : K) ∈ pullback F.X F.π R) : (1 : K) ∈ pullback F.X F.π R' := by
  rw [(Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p).gen h.2.2.1 (BoundaryIdealCoherence.isCoherentIdeal_pullback_boundaryIdeal h) hR hR' hle]
  exact subset_spanIn _ _ h1

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := by
  unfold unitMonomial; exact Units.ne_zero _

theorem exists_isUnitIn_div_of_one_not_mem_pullback (h : IsGoodChartSpace p F D V) {R R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') (h1 : (1 : K) ∉ pullback F.X F.π R') {m' : K} (hm' : m' ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R') :
    ∃ m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, IsUnitIn R' (m' / m) := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hV := h.2.2.1
  have h1R : (1 : K) ∉ pullback F.X F.π R := fun h1R => h1 (one_mem_pullback_of_le h hR hR' hle h1R)
  obtain ⟨A, r, Q, e, α, β, hA, hRA, hAV, ⟨T⟩, hb, -, -⟩ := exists_centered_chart_inside p K F D V h R hR h1R
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hR'A : R' ∈ spec A := hVr.chart_mem hV hAV hR' (hAR.trans hle)
  have hαR' : unitMonomial e α ∈ nonUnitsIn R' := by
    refine ⟨MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hR'A T.αmem, fun hu => h1 ?_⟩
    rw [(hb R' hR'A).1]
    exact mem_spanIn_singleton.2 ⟨(unitMonomial e α)⁻¹, hu.2.2, by rw [inv_mul_cancel₀ hu.2.1]⟩
  have hβR' : unitMonomial e β ∈ R' := MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hR'A T.βint.1
  have hdiv : ∃ n : ℕ, unitMonomial e (n • β) / m' ∈ R' := by
    have h2 : unitMonomial e β ∈ radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R') := by
      rw [(hb R' hR'A).2]; exact subset_radicalIn (Set.singleton_subset_iff.2 hβR') rfl
    obtain ⟨-, n, hn⟩ := h2
    obtain ⟨-, N, hN⟩ := spanIn_subset_radicalIn hm'.2.2 hn
    obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton.1 hN
    refine ⟨n * N, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_nsmul, pow_mul, hce, mul_div_assoc, div_self hm'.2.1, mul_one]
    exact hc
  obtain ⟨q, hq, u, hu, hm'eq⟩ := (chartMonomialExpansionProperties_powerSeriesBaseRing p K A p Q e α β Fact.out (MonomialIntegralClosure.not_isUnit_natCast_residueChar p)
    T R' hR'A hαR').2.2.1 m' hm'.1 hm'.2.1 hdiv
  refine ⟨unitMonomial e q, ⟨MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hRA hq, unitMonomial_ne_zero e q, fun f hf => ?_⟩, ?_⟩
  · have hbR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ R :=
      (hI.at_pt (isOpenSubspace_self hVr hV) (BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors h) hR).1
    have hf' : f ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R) := subset_radicalIn hbR hf
    rw [(hb R hRA).2] at hf'
    refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction.mem_radicalIn_singleton_trans hf' ?_
    obtain ⟨n, hn⟩ := T.βint.2 q hq
    refine ⟨MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hRA T.βint.1, n, mem_spanIn_singleton.2
      ⟨unitMonomial e (n • β - q), MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hRA hn, ?_⟩⟩
    rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_nsmul, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_add, sub_add_cancel]
  · rw [hm'eq, mul_div_assoc, div_self (unitMonomial_ne_zero e q), mul_one]; exact hu

end

section
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def HasDualMonomialsOffCenter : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
  IsGoodChartSpace p F D V → ∀ R ∈ V, ∀ u ∈ V, R ≤ u → (1 : K) ∈ pullback F.X F.π R →
    HasDualMonomialsAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) V R u

def HasDualMonomialsOverCenter : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
  IsGoodChartSpace p F D V → ∀ R ∈ V, ∀ u ∈ V, R ≤ u → (1 : K) ∉ pullback F.X F.π R → (1 : K) ∈ pullback F.X F.π u →
    HasDualMonomialsAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) V R u

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DualMonomials
