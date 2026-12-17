import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SncMonomialLattice
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogStratifiedSpace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart hiding isUnitIn_div isUnitIn_inv isUnitIn_mono isUnitIn_mul isUnitIn_one isUnitIn_pow isUnitIn_zpow ord_eq_of_isUnitIn_div_zpow

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def MonomialsAreChartMonomialsUpToUnits (π : IdealSheaf k K) (V : PointSpace k K) (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) : Prop :=
  ∀ R' ∈ V, R ≤ R' → ∀ m ∈ boundaryMonoid π R', ∃ b ∈ Q, IsUnitIn R' (m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b)

structure LogStratifiedSpace (πb : IdealSheaf k K) (V : PointSpace k K) : Prop where
  var : IsNormalVariety V
  idl : IsCoherentIdeal V πb
  good : ∀ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular πb R
  cosp : ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' → ∀ m' ∈ boundaryMonoid πb R', ∃ m ∈ boundaryMonoid πb R, IsUnitIn R' (m' / m)
  face : ∀ R ∈ V, ∀ (C : LogCoordinates R (πb R)) (F : AddSubmonoid (Fin C.r → ℤ)), F ≤ C.Q →
    (∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ F → a ∈ F) →
    ∃ η ∈ spec R, (∀ a ∈ F, IsUnitIn η (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) ∧
      ∀ R' ∈ spec R, ((∀ a ∈ C.Q, a ∉ F → ¬ IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) ↔ R' ≤ η)

theorem exists_unit_monomialsAreChartMonomialsUpToUnits [FaithfulSMul k K] {V : PointSpace k K} {πb : IdealSheaf k K} (h : LogStratifiedSpace πb V) {A R : Subalgebra k K} (_hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (_hRA : R ∈ spec A) (_hAV : spec A ⊆ V) (_hS : ∃ S : Set K, S.Finite ∧ IsGeneratedOn A πb S) (hR : R ∈ V)
    (C : LogCoordinates R (πb R)) : ∃ s ∈ A, IsUnitIn R s ∧ MonomialsAreChartMonomialsUpToUnits πb V R C.e C.Q := by
  refine ⟨1, A.one_mem, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_one R, fun R' hR' hle m hm => ?_⟩
  obtain ⟨m₀, hm₀, hu⟩ := h.cosp R hR R' hR' hle m hm
  obtain ⟨a, ha, hu₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial C hm₀
  refine ⟨a, ha, ?_⟩
  have h0 : m₀ ≠ 0 := hm₀.2.1
  have : m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a = (m / m₀) * (m₀ / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) := by
    have : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a ≠ 0 := Units.ne_zero _
    field_simp
  rw [this]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_mul hu (isUnitIn_of_le hle hu₀)

theorem exists_spec_point_of_face {V : PointSpace k K} {πb : IdealSheaf k K} (h : LogStratifiedSpace πb V) {R : Subalgebra k K} (hR : R ∈ V)
    (C : LogCoordinates R (πb R)) (F : AddSubmonoid (Fin C.r → ℤ)) (hFQ : F ≤ C.Q)
    (hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ F → a ∈ F) :
    ∃ η ∈ spec R, (∀ a ∈ F, IsUnitIn η (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) ∧
      ∀ R' ∈ spec R, ((∀ a ∈ C.Q, a ∉ F → ¬ IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) ↔ R' ≤ η) :=
  h.face R hR C F hFQ hface

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

lemma exists_chartMonomial_isUnitIn_div {π : IdealSheaf k K} {V : PointSpace k K} {R0 : Subalgebra k K} {r : ℕ}
    {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} (hL : MonomialsAreChartMonomialsUpToUnits π V R0 e Q) {ξ : Subalgebra k K}
    (hξV : ξ ∈ V) (hRξ : R0 ≤ ξ) {m : K}
    (hm : m ∈ boundaryMonoid π ξ) : ∃ a ∈ Q, IsUnitIn ξ (m / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a) :=
  hL ξ hξV hRξ m hm

lemma le_of_isStratum_of_not_isUnitIn (hB : ChartAxioms k) (hV : VarietyProperties k) {π : IdealSheaf k K}
    {V : PointSpace k K} (hVv : IsNormalVariety V) {A' : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {R0 : Subalgebra k K} (hL : MonomialsAreChartMonomialsUpToUnits π V R0 e Q) (hA'V : spec A' ⊆ V) {ξ ηG : Subalgebra k K} (hξV : ξ ∈ V)
    (hA'ξ : A' ≤ ξ) (hR0ξ : R0 ≤ ξ) (hst : IsStratum π ξ) (hηGs : ηG ∈ spec ξ)
    (hnu : ∀ b ∈ Q, ¬ IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b) → ¬ IsUnitIn ηG (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b)) : ηG ≤ ξ := by
  have hξA' : ξ ∈ spec A' := hV.chart_mem hVv hA'V hξV hA'ξ
  obtain ⟨hLηG, hξηG, hloc⟩ := hB.spec_iff.mp hηGs
  have hmono : ∀ z ∈ nonUnitsIn ξ ∩ boundaryMonoid π ξ, z ∈ nonUnitsIn ηG := by
    rintro z ⟨hzN, hzM⟩
    obtain ⟨b, hb, hu⟩ := hL ξ hξV hR0ξ z hzM
    have hbn : ¬ IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b) := fun h => hzN.2 (isUnitIn_of_isUnitIn_div (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.monomial_ne_zero e b) hu h)
    refine ⟨hξηG hzN.1, fun hzU => hnu b hb hbn ?_⟩
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_div hzU (isUnitIn_of_le hξηG hu)
    have e1 : z / (z / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b := by field_simp [hzU.2.1]
    rwa [e1] at h1
  intro w hw
  obtain ⟨a', ha', b', hb', hb'U, rfl⟩ := hloc w hw
  have hb'ξ : IsUnitIn ξ b' := by
    by_contra hn
    obtain ⟨-, n, hn'⟩ := hst.2 ⟨hb', hn⟩
    have h2 : spanIn ξ (nonUnitsIn ξ ∩ boundaryMonoid π ξ) ⊆ nonUnitsIn ηG := by
      intro w hw
      rw [← hB.nonU_add hLηG]
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.spanIn_subset_of_le hξηG _ (spanIn_mono hmono hw)
    exact (h2 hn').2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_pow hb'U n)
  rw [div_eq_mul_inv]; exact ξ.mul_mem ha' hb'ξ.2.2

lemma exists_component_not_isUnitIn (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hKr : KrullDomainProperty k) {V : PointSpace k K} {πb : IdealSheaf k K} (hGS : LogStratifiedSpace πb V) {η : Subalgebra k K} (hηV : η ∈ V)
    {f : K} (hfM : f ∈ boundaryMonoid (πb) η) (hfN : ¬ IsUnitIn η f) :
    ∃ ξ ∈ components V (πb) η, ¬ IsUnitIn ξ f := by
  obtain ⟨hVv, hπI, hgood, -, -⟩ := id hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (πb) := hπI
  obtain ⟨A, hA, hηA, -⟩ := hV.pt hVv hηV
  obtain ⟨ξ, hξη, hdvr, hfξ⟩ := hKr.ex ⟨A, hA, hηA⟩ ⟨hfM.1, hfN⟩ hfM.2.1
  have hξ := (hV.gen hVv hηV).mp hξη
  have hfMξ := mem_boundaryMonoid_of_le hI hVv hπI hηV hξ.1 hξ.2 hfM
  have hNU := nonUnitsIn_subset_radicalIn_of_dvr hB ⟨hfMξ.1, hfξ⟩ hfMξ.2.1
  have hst : IsStratum (πb) ξ := ⟨hgood ξ hξ.1, fun x hx => radicalIn_subset_of_subset (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨hfMξ.1, hfξ⟩, hfMξ⟩) (hNU hx)⟩
  obtain ⟨Aξ, hAξ, hξAξ, -⟩ := hV.pt hVv hξ.1
  have hPtξ : IsChartPoint ξ := ⟨Aξ, hAξ, hξAξ⟩
  obtain ⟨C⟩ := hgood ξ hξ.1
  have hc0 : C.c = 0 := numParameters_eq_zero hB hPtξ C hst.2
  have hLξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξAξ).1
  let T : Set K := {g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a}
  have hmaxT : nonUnitsIn ξ = spanIn ξ T := by
    have : IsEmpty (Fin C.c) := by rw [hc0]; infer_instance
    rw [C.maxl, Set.range_eq_empty, Set.union_empty]; rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖM := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨t, ⟨a₁, ha₁, ha₁0, rfl⟩, -, ht⟩ :=
    hB.gen_of_princ hLξ hϖ0 (hmaxT.symm.trans (nonUnitsIn_eq_spanIn_of_maximalIdeal_eq_span hB hϖM))
  have hmaxt : nonUnitsIn ξ = spanIn ξ {Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₁} := hmaxT.trans ht
  have hπξ : πb ξ ⊆ ξ := (hI.at_pt hVo hπ hξ.1).1
  obtain ⟨htM, htN⟩ := monomial_mem_boundaryMonoid hπξ C ha₁
  refine ⟨ξ, ⟨hξ.1, hξ.2, hst, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₁, htM, (htN.mpr ha₁0).2, fun m hm => ?_⟩, hfξ⟩
  exact exists_isUnitIn_div_pow_of_dvr hB htM.1 hmaxt hm.1 hm.2.1

lemma isBoundaryComponent_of_isDiscreteValuationRing (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    {V : PointSpace k K} {πb : IdealSheaf k K} (hGS : LogStratifiedSpace πb V) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    [IsDiscreteValuationRing ξ] {f : K} (hfMξ : f ∈ boundaryMonoid (πb) ξ) (hfξ : ¬ IsUnitIn ξ f) :
    IsBoundaryComponent (πb) ξ := by
  obtain ⟨hVv, hπI, hgood, -, -⟩ := id hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (πb) := hπI
  have hNU := nonUnitsIn_subset_radicalIn_of_dvr hB ⟨hfMξ.1, hfξ⟩ hfMξ.2.1
  have hst : IsStratum (πb) ξ := ⟨hgood ξ hξV, fun x hx => radicalIn_subset_of_subset (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨hfMξ.1, hfξ⟩, hfMξ⟩) (hNU hx)⟩
  obtain ⟨Aξ, hAξ, hξAξ, -⟩ := hV.pt hVv hξV
  have hPtξ : IsChartPoint ξ := ⟨Aξ, hAξ, hξAξ⟩
  obtain ⟨C⟩ := hgood ξ hξV
  have hc0 : C.c = 0 := numParameters_eq_zero hB hPtξ C hst.2
  have hLξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξAξ).1
  let T : Set K := {g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a}
  have hmaxT : nonUnitsIn ξ = spanIn ξ T := by
    have : IsEmpty (Fin C.c) := by rw [hc0]; infer_instance
    rw [C.maxl, Set.range_eq_empty, Set.union_empty]; rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖM := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨t, ⟨a₁, ha₁, ha₁0, rfl⟩, -, ht⟩ :=
    hB.gen_of_princ hLξ hϖ0 (hmaxT.symm.trans (nonUnitsIn_eq_spanIn_of_maximalIdeal_eq_span hB hϖM))
  have hmaxt : nonUnitsIn ξ = spanIn ξ {Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₁} := hmaxT.trans ht
  have hπξ : πb ξ ⊆ ξ := (hI.at_pt hVo hπ hξV).1
  obtain ⟨htM, htN⟩ := monomial_mem_boundaryMonoid hπξ C ha₁
  exact ⟨hst, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₁, htM, (htN.mpr ha₁0).2, fun m hm => exists_isUnitIn_div_pow_of_dvr hB htM.1 hmaxt hm.1 hm.2.1⟩

end

section
variable {k : Type u} [CommRing k]

theorem exists_monomial_isUnitIn_div_of_le (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) {K : Type u} [Field K] [Algebra k K]
    [FaithfulSMul k K] {V : PointSpace k K} {πb : IdealSheaf k K}
    (h : LogStratifiedSpace πb V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') {m' : K}
    (hm' : m' ∈ boundaryMonoid (πb) R') : ∃ m ∈ boundaryMonoid (πb) R, IsUnitIn R' (m' / m) :=
  h.cosp R hR R' hR' hle m' hm'

theorem exists_monomialLattice_eq_one_of_logStratifiedSpace (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (πb : IdealSheaf k K) (V : PointSpace k K), LogStratifiedSpace πb V →
    ∀ R ∈ V, ∀ ξ : components V (πb) R, ∃ l ∈ monomialLattice V (πb) R, l ξ = 1 := by
  intro K _ _ _ πb V h R hR ξ
  obtain ⟨ξ, hξV, hRξ, hc⟩ := ξ
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator hc
  obtain ⟨m, hm, hu⟩ := exists_monomial_isUnitIn_div_of_le hB hI hVr h hR hξV hRξ hg.1
  refine ⟨tropicalization V (πb) R m, AddSubgroup.subset_closure ⟨m, hm, rfl⟩, ?_⟩
  show ord (πb) ξ m = 1
  refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.ord_eq_of_isUnitIn_div_zpow (n := 1) hg ?_
  have h0 := ne_zero_of_isMonomialGenerator hg
  have hm0 := ne_zero_of_mem_boundaryMonoid hm
  have : m / g ^ (1 : ℤ) = (g / m)⁻¹ := by rw [zpow_one, inv_div]
  rw [this]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_inv hu

theorem boundaryMonoid_generization_of_logStratifiedSpace (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (πb : IdealSheaf k K) (V : PointSpace k K), LogStratifiedSpace πb V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ boundaryMonoid (πb) R, IsUnitIn R' m ∧ ∀ ξ ∈ components V (πb) R, (R' ≤ ξ ↔ ord (πb) ξ m = 0)) ∧
      ∀ m' ∈ boundaryMonoid (πb) R', ∃ m ∈ boundaryMonoid (πb) R, IsUnitIn R' (m' / m) := by
  intro K _ _ _ πb V h R hR R' hR' hle
  refine ⟨?_, fun m' hm' => exists_monomial_isUnitIn_div_of_le hB hI hVr h hR hR' hle hm'⟩
  classical
  have hV := h.var
  have hπ := h.idl
  have hpt := isChartPoint_of_mem hVr hV hR
  have hπR : πb R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1
  obtain ⟨C⟩ := h.good R hR
  have hMQ' := fun a (ha : a ∈ C.Q) => monomial_mem_boundaryMonoid hπR C ha
  have hmemR : ∀ a ∈ C.Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a ∈ R := fun a ha => (hMQ' a ha).1.1
  obtain ⟨T, hT, -⟩ := C.fg.exists_minimal_closure_eq
  have hTQ : ∀ t ∈ T, t ∈ C.Q := fun t ht => by rw [← hT]; exact AddSubmonoid.subset_closure (Finset.mem_coe.2 ht)
  set T' := T.filter (fun t => IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e t)) with hT'
  have haQ : (∑ t ∈ T', t) ∈ C.Q := AddSubmonoid.sum_mem _ (fun t ht => hTQ t (Finset.mem_filter.1 ht).1)
  have hma : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (∑ t ∈ T', t) = ∏ t ∈ T', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e t := monomial_sum C.e T' (fun t => t)
  have hmu : IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (∑ t ∈ T', t)) := by
    rw [hma]; exact isUnitIn_prod _ _ (fun t ht => (Finset.mem_filter.1 ht).2)
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (∑ t ∈ T', t), (hMQ' _ haQ).1, hmu, ?_⟩
  rintro ξ ⟨hξV, hRξ, hc⟩
  have hpξ := isChartPoint_of_mem hVr hV hξV
  have hmξ := mem_boundaryMonoid_of_le hI hV hπ hR hξV hRξ (hMQ' _ haQ).1
  rw [((ord_mul_div_on_boundaryMonoid K _ ξ hpξ hc).1 _ hmξ _ hmξ).2.2.2]
  refine ⟨fun hR'ξ => isUnitIn_of_le hR'ξ hmu, fun hu => ?_⟩
  have hT'u : ∀ t ∈ T', IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e t) := by
    intro t ht
    rw [hma, ← Finset.mul_prod_erase T' _ ht] at hu
    exact isUnitIn_left_of_isUnitIn_mul (hRξ (hmemR t (hTQ t (Finset.mem_filter.1 ht).1)))
      (prod_mem fun i hi => hRξ (hmemR i (hTQ i (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).1))) hu
  have hup : ∀ b ∈ C.Q, IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b) → IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b) := by
    intro b hb
    rw [← hT] at hb
    induction hb using AddSubmonoid.closure_induction with
    | mem t ht => intro hu'; exact hT'u t (Finset.mem_filter.2 ⟨Finset.mem_coe.1 ht, hu'⟩)
    | zero => intro _; rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial_zero]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_one ξ
    | add x y hx hy ihx ihy =>
      intro hu'
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial_add] at hu' ⊢
      have hxR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e x ∈ R' := hle (hmemR x (hT ▸ hx))
      have hyR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e y ∈ R' := hle (hmemR y (hT ▸ hy))
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_mul (ihx (isUnitIn_left_of_isUnitIn_mul hxR hyR hu')) (ihy (isUnitIn_right_of_isUnitIn_mul hxR hyR hu'))
  let F : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {b | b ∈ C.Q ∧ IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b)}
      zero_mem' := ⟨C.Q.zero_mem, by rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial_zero]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_one ξ⟩
      add_mem' := fun {x y} hx hy => ⟨C.Q.add_mem hx.1 hy.1, by rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial_add]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_mul hx.2 hy.2⟩ }
  have hFQ : F ≤ C.Q := fun b hb => hb.1
  have hface : ∀ x ∈ C.Q, ∀ y ∈ C.Q, x + y ∈ F → x ∈ F := fun x hx y hy hxy =>
    ⟨hx, isUnitIn_left_of_isUnitIn_mul (hRξ (hmemR x hx)) (hRξ (hmemR y hy)) (by rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial_add]; exact hxy.2)⟩
  obtain ⟨η, hηR, -, hη⟩ := exists_spec_point_of_face h hR C F hFQ hface
  have hξR : ξ ∈ spec R := (hVr.gen hV hR).2 ⟨hξV, hRξ⟩
  have hR'R : R' ∈ spec R := (hVr.gen hV hR).2 ⟨hR', hle⟩
  have hξη : ξ ≤ η := (hη ξ hξR).1 (fun b hb hbF hu => hbF ⟨hb, hu⟩)
  have hR'η : R' ≤ η := (hη R' hR'R).1 (fun b hb hbF hu => hbF ⟨hb, hup b hb hu⟩)
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator hc
  have hlocξ := (hB.pt hpξ).1
  have hηξ : η ∈ spec ξ := hB.mid hηR hRξ hξη
  obtain ⟨a₀, ha₀Q, _, hrad⟩ := C.bdry
  have hm0R : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀ ∈ radicalIn R (πb R) := by
    rw [hrad]; exact subset_radicalIn (Set.singleton_subset_iff.2 (hmemR a₀ ha₀Q)) (Set.mem_singleton _)
  obtain ⟨_, N, hN⟩ := hm0R
  have hNξ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀ ^ N ∈ nonUnitsIn ξ := by
    apply subset_nonUnitsIn_of_isBoundaryComponent hc
    rw [hI.gen hV hπ hR hξV hRξ]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.spanIn_subset_of_le hRξ _ hN
  have ha₀F : a₀ ∉ F := fun hF => hNξ.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.MonomialCoordinates.isUnitIn_pow hF.2 N)
  have hηa₀ : ¬ IsUnitIn η (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀) := (hη η hηR).2 le_rfl a₀ ha₀Q ha₀F
  have hgη : ¬ IsUnitIn η g := fun hgu =>
    hηa₀ (isUnitIn_of_isMonomialGenerator_of_le hg (mem_boundaryMonoid_of_le hI hV hπ hR hξV hRξ (hMQ' a₀ ha₀Q).1) hξη hgu)
  have := eq_of_mem_spec_of_not_isUnitIn hB hlocξ hc hg hηξ hgη
  rw [← this]; exact hR'η

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogStratifiedSpace
