import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupGoodness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood (ExistsToricChartAtPoint ExistsFacePrime IsLogRegularOfLogBlowupPoint)
universe u
variable {k : Type u} [CommRing k] {mt : ℕ} {t : Fin mt → k}

theorem algebraMap_mem_pullback_of_isGoodLogSetting {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X V : PointSpace k K} {π₀ : IdealSheaf k K} (h : IsGoodLogSetting X π₀ V)
    (htX : (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R)) {R : Subalgebra k K} (hR : R ∈ V) (i : Fin mt) : algebraMap k K (t i) ∈ pullback X π₀ R := by
  obtain ⟨R₀, hR₀, hdom⟩ := h.2.2.2.1 R hR
  exact Submodule.subset_span ⟨R₀, hR₀, hdom, htX R₀ hR₀ i⟩

theorem exists_away_isToricChart (hGC : ExistsToricChartAtPoint k t) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X V : PointSpace k K}
    {π₀ : IdealSheaf k K} (h : IsGoodLogSetting X π₀ V) (htX : (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R)) {A R : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hRA : R ∈ spec A) (hAV : spec A ⊆ V)
    (hS : ∃ S : Set K, S.Finite ∧ IsGeneratedOn A (pullback X π₀) S) (hR : R ∈ V) (C : LogCoordinates R (pullback X π₀ R)) :
    ∃ s ∈ A, IsUnitIn R s ∧ IsToricChart (pullback X π₀) (away A s) C.e C.Q := by
  obtain ⟨p, hp, hpn, hpX⟩ := h.2.2.2.2.2.1
  exact hGC K (pullback X π₀) A R p hp hpn hA hRA hS (fun R' hR' => natCast_mem_pullback h hpX (hAV hR'))
    (fun R' hR' i => algebraMap_mem_pullback_of_isGoodLogSetting h htX (hAV hR') i) (h.2.2.2.2.2.2 R hR)
    (fun R' hR' => h.2.2.2.2.1 R' (hAV hR')) C

theorem exists_prime_of_face (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hFP : ExistsFacePrime k t) {K : Type u} [Field K] [Algebra k K]
    [FaithfulSMul k K] {X V : PointSpace k K} {π₀ : IdealSheaf k K} (h : IsGoodLogSetting X π₀ V) (htX : (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R)) {R : Subalgebra k K} (hR : R ∈ V)
    (C : LogCoordinates R (pullback X π₀ R)) (F : AddSubmonoid (Fin C.r → ℤ)) (hFQ : F ≤ C.Q)
    (hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ F → a ∈ F) :
    ∃ η ∈ spec R, (∀ a ∈ F, IsUnitIn η (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) ∧
      ∀ R' ∈ spec R, ((∀ a ∈ C.Q, a ∉ F → ¬ IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a)) ↔ R' ≤ η) := by
  obtain ⟨p, hp, hpn, hpX⟩ := h.2.2.2.2.2.1
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt h.2.2.1 hR
  obtain ⟨S, hSf, hSA, _, hgen⟩ := isCoherentIdeal_pullback hI hVr h A hA hAV
  exact hFP K (pullback X π₀) A R p hp hpn hA hRA ⟨S, hSf, hSA, hgen⟩ (fun R' hR' => natCast_mem_pullback h hpX (hAV hR'))
    (fun R' hR' i => algebraMap_mem_pullback_of_isGoodLogSetting h htX (hAV hR') i) (h.2.2.2.2.2.2 R hR) C F hFQ hface

theorem exists_boundaryMonoid_div_isUnitIn_of_le (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hGC : ExistsToricChartAtPoint k t) {K : Type u} [Field K] [Algebra k K]
    [FaithfulSMul k K] {X V : PointSpace k K} {π₀ : IdealSheaf k K}
    (h : IsGoodLogSetting X π₀ V) (htX : (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R)) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') {m' : K}
    (hm' : m' ∈ boundaryMonoid (pullback X π₀) R') : ∃ m ∈ boundaryMonoid (pullback X π₀) R, IsUnitIn R' (m' / m) := by
  have hV := h.2.2.1
  have hπ := isCoherentIdeal_pullback hI hVr h
  obtain ⟨C⟩ := h.2.2.2.2.1 R hR
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, hSf, hSA, _, hgen⟩ := hπ A hA hAV
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨s, hsA, hsu, hlog⟩ := exists_away_isToricChart hGC h htX hA hRA hAV ⟨S, hSf, hSA, hgen⟩ hR C
  obtain ⟨hBc, hspec⟩ := hB.away_chart hA hsA hsu.2.1
  have hR'B : R' ∈ spec (away A s) := by
    rw [hspec]; exact ⟨hVr.chart_mem hV hAV hR' (hAR.trans hle), isUnitIn_mono hle hsu⟩
  obtain ⟨C', φ, hQ', hφu⟩ := (hlog.2.2.2 R' hR'B)
  obtain ⟨a', ha', hu'⟩ := exists_isUnitIn_div_monomial C' hm'
  rw [hQ'] at ha'
  obtain ⟨a, haQ, rfl⟩ := AddSubmonoid.mem_map.1 ha'
  have hmR := (monomial_mem_boundaryMonoid (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1 C haQ).1
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a, hmR, ?_⟩
  have h1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a ≠ 0 := Units.ne_zero _
  have h2 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C'.e (φ a) ≠ 0 := Units.ne_zero _
  have : m' / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a = (m' / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C'.e (φ a)) / (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C'.e (φ a)) := by
    field_simp
  rw [this]; exact isUnitIn_div hu' (hφu a)

theorem exists_monomialLattice_apply_eq_one (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hGC : ExistsToricChartAtPoint k t) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ ξ : components V (pullback X π₀) R, ∃ l ∈ monomialLattice V (pullback X π₀) R, l ξ = 1 := by
  intro K _ _ _ X π₀ V h htX R hR ξ
  obtain ⟨ξ, hξV, hRξ, hc⟩ := ξ
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator hc
  obtain ⟨m, hm, hu⟩ := exists_boundaryMonoid_div_isUnitIn_of_le hB hI hVr hGC h htX hR hξV hRξ hg.1
  refine ⟨tropicalization V (pullback X π₀) R m, AddSubgroup.subset_closure ⟨m, hm, rfl⟩, ?_⟩
  show ord (pullback X π₀) ξ m = 1
  refine ord_eq_of_isUnitIn_div_zpow (n := 1) hg ?_
  have h0 := ne_zero_of_isMonomialGenerator hg
  have hm0 := ne_zero_of_mem_boundaryMonoid hm
  have : m / g ^ (1 : ℤ) = (g / m)⁻¹ := by rw [zpow_one, inv_div]
  rw [this]; exact isUnitIn_inv hu

theorem boundaryMonoid_generization_of_le (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hVr : VarietyProperties k) (hGC : ExistsToricChartAtPoint k t) (hFP : ExistsFacePrime k t) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ boundaryMonoid (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ components V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ boundaryMonoid (pullback X π₀) R', ∃ m ∈ boundaryMonoid (pullback X π₀) R, IsUnitIn R' (m' / m) := by
  intro K _ _ _ X π₀ V h htX R hR R' hR' hle
  refine ⟨?_, fun m' hm' => exists_boundaryMonoid_div_isUnitIn_of_le hB hI hVr hGC h htX hR hR' hle hm'⟩
  classical
  have hV := h.2.2.1
  have hπ := isCoherentIdeal_pullback hI hVr h
  have hpt := isChartPoint_of_mem hVr hV hR
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt (isOpenSubspace_self hVr hV) hπ hR).1
  obtain ⟨C⟩ := h.2.2.2.2.1 R hR
  have hMQ' := fun a (ha : a ∈ C.Q) => monomial_mem_boundaryMonoid hπR C ha
  have hmemR : ∀ a ∈ C.Q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a ∈ R := fun a ha => (hMQ' a ha).1.1
  obtain ⟨T, hT, -⟩ := C.fg.exists_minimal_closure_eq
  have hTQ : ∀ t ∈ T, t ∈ C.Q := fun t ht => by
    rw [← hT]; exact AddSubmonoid.subset_closure (Finset.mem_coe.2 ht)
  set T' := T.filter (fun t => IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e t)) with hT'
  have haQ : (∑ t ∈ T', t) ∈ C.Q :=
    AddSubmonoid.sum_mem _ (fun t ht => hTQ t (Finset.mem_filter.1 ht).1)
  have hma : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (∑ t ∈ T', t) = ∏ t ∈ T', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e t := monomial_sum C.e T' (fun t => t)
  have hmu : IsUnitIn R' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (∑ t ∈ T', t)) := by
    rw [hma]; exact isUnitIn_prod _ _ (fun t ht => (Finset.mem_filter.1 ht).2)
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e (∑ t ∈ T', t), (hMQ' _ haQ).1, hmu, ?_⟩
  rintro ξ ⟨hξV, hRξ, hc⟩
  have hpξ := isChartPoint_of_mem hVr hV hξV
  have hmξ := mem_boundaryMonoid_of_le hI hV hπ hR hξV hRξ (hMQ' _ haQ).1
  rw [((ord_mul_div_on_boundaryMonoid K _ ξ hpξ hc).1 _ hmξ _ hmξ).2.2.2]
  refine ⟨fun hR'ξ => isUnitIn_mono hR'ξ hmu, fun hu => ?_⟩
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
    | zero => intro _; rw [monomial_zero]; exact isUnitIn_one ξ
    | add x y hx hy ihx ihy =>
      intro hu'
      rw [monomial_add] at hu' ⊢
      have hxR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e x ∈ R' := hle (hmemR x (hT ▸ hx))
      have hyR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e y ∈ R' := hle (hmemR y (hT ▸ hy))
      exact isUnitIn_mul (ihx (isUnitIn_left_of_isUnitIn_mul hxR hyR hu')) (ihy (isUnitIn_right_of_isUnitIn_mul hxR hyR hu'))
  let F : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {b | b ∈ C.Q ∧ IsUnitIn ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e b)}
      zero_mem' := ⟨C.Q.zero_mem, by rw [monomial_zero]; exact isUnitIn_one ξ⟩
      add_mem' := fun {x y} hx hy => ⟨C.Q.add_mem hx.1 hy.1, by rw [monomial_add]; exact isUnitIn_mul hx.2 hy.2⟩ }
  have hFQ : F ≤ C.Q := fun b hb => hb.1
  have hface : ∀ x ∈ C.Q, ∀ y ∈ C.Q, x + y ∈ F → x ∈ F := fun x hx y hy hxy =>
    ⟨hx, isUnitIn_left_of_isUnitIn_mul (hRξ (hmemR x hx)) (hRξ (hmemR y hy)) (by rw [← monomial_add]; exact hxy.2)⟩
  obtain ⟨η, hηR, -, hη⟩ := exists_prime_of_face hI hVr hFP h htX hR C F hFQ hface
  have hξR : ξ ∈ spec R := (hVr.gen hV hR).2 ⟨hξV, hRξ⟩
  have hR'R : R' ∈ spec R := (hVr.gen hV hR).2 ⟨hR', hle⟩
  have hξη : ξ ≤ η := (hη ξ hξR).1 (fun b hb hbF hu => hbF ⟨hb, hu⟩)
  have hR'η : R' ≤ η := (hη R' hR'R).1 (fun b hb hbF hu => hbF ⟨hb, hup b hb hu⟩)
  obtain ⟨g, hg⟩ := exists_isMonomialGenerator hc
  have hlocξ := (hB.pt hpξ).1
  have hηξ : η ∈ spec ξ := hB.mid hηR hRξ hξη
  obtain ⟨a₀, ha₀Q, _, hrad⟩ := C.bdry
  have hm0R : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀ ∈ radicalIn R (pullback X π₀ R) := by
    rw [hrad]; exact subset_radicalIn (Set.singleton_subset_iff.2 (hmemR a₀ ha₀Q)) (Set.mem_singleton _)
  obtain ⟨_, N, hN⟩ := hm0R
  have hNξ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀ ^ N ∈ nonUnitsIn ξ := by
    apply subset_nonUnitsIn_of_isBoundaryComponent hc
    rw [hI.gen hV hπ hR hξV hRξ]; exact spanIn_subset_of_le hRξ _ hN
  have ha₀F : a₀ ∉ F := fun hF => hNξ.2 (isUnitIn_pow hF.2 N)
  have hηa₀ : ¬ IsUnitIn η (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a₀) := (hη η hηR).2 le_rfl a₀ ha₀Q ha₀F
  have hgη : ¬ IsUnitIn η g := fun hgu =>
    hηa₀ (isUnitIn_of_isMonomialGenerator_of_le hg (mem_boundaryMonoid_of_le hI hV hπ hR hξV hRξ (hMQ' a₀ ha₀Q).1) hξη hgu)
  have := eq_of_mem_spec_of_not_isUnitIn hB hlocξ hc hg hηξ hgη
  rw [← this]; exact hR'η

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata
