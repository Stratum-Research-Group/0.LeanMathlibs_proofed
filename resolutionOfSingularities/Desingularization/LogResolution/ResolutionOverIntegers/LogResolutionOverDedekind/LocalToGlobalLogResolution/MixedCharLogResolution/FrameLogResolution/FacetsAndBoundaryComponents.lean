import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FacetsOfRegularSncChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem exists_isBoundaryComponent_of_isFacetFunctional (hSR : IsRegularLocalRingOfSnc k) (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {V : PointSpace k K} (hV : IsNormalVariety V)
    (hAV : spec A ⊆ V) {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)}
    (hBd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β)
    (hUD : ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) {R : Subalgebra k K}
    (hR : R ∈ spec A) {φ : (Fin r → ℤ) →+ ℤ} (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    (hφR : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) (hφα : φ α = 0)
    (hI : (Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e φ}).IsPrime)
    (hIn : ∀ a ∈ Q, ∀ x : R, (x : K) = unitMonomial e a → x ∈ Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e φ} → φ a ≠ 0) :
    ∃ (P : Ideal A) (ξ : Subalgebra k K), P.IsPrime ∧ ξ = localizationAt A P ∧
      (∀ c : A, c ∈ P → (c : K) ∈ spanIn R (faceComplementMonomials Q e φ)) ∧ R ≤ ξ ∧ IsBoundaryComponent (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ ∧
      (∀ a, ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧ (∀ a ∈ Q, φ a ≠ 0 → ¬ IsUnitIn ξ (unitMonomial e a)) := by
  have hrad : ∀ R' ∈ spec A, radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R') = radicalIn R' {unitMonomial e β} :=
    fun R' h => (hBd R' h).2
  classical
  have hAR := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.le_of_mem_spec hR
  let I : Ideal R := Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e φ}
  let P : Ideal A := I.comap (Subalgebra.inclusion hAR)
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  let ξ := localizationAt A P
  have hξA : ξ ∈ spec A := ⟨P, hP, rfl⟩
  have hIiff : ∀ a (ha : a ∈ Q), ((⟨unitMonomial e a, hAR (unitMonomial_mem_chart T ha)⟩ : R) ∈ I ↔ φ a ≠ 0) := by
    intro a ha
    constructor
    · intro hmem; exact hIn a ha _ rfl hmem
    · intro h0
      exact Ideal.subset_span ⟨a, ha, fun h => h0 h.2, rfl⟩
  have hnon : ∀ a ∈ Q, φ a ≠ 0 → ¬ IsUnitIn ξ (unitMonomial e a) := fun a ha h =>
    (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP ⟨_, unitMonomial_mem_chart T ha⟩).1 ((hIiff a ha).2 h)
  have hunit : ∀ a ∈ Q, φ a = 0 → IsUnitIn ξ (unitMonomial e a) := fun a ha h =>
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt (b := ⟨_, unitMonomial_mem_chart T ha⟩) (fun hm => (hIiff a ha).1 hm h)
  have hker : ∀ b, φ b = 0 → IsUnitIn ξ (unitMonomial e b) := by
    intro b hb
    obtain ⟨a₁, ha₁, a₂, ha₂, h₁, h₂, rfl⟩ := hφ.2.2 b hb
    rw [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_sub]; exact LocalToricChart.isUnitIn_div (hunit a₁ ha₁ h₁) (hunit a₂ ha₂ h₂)
  obtain ⟨a₁, ha₁Q, ha₁⟩ := hφ.2.1
  have hU4 : ∀ b, IsUnitIn ξ (unitMonomial e b / unitMonomial e a₁ ^ (φ b)) := fun b => by
    rw [← unitMonomial_zsmul, ← Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_sub]; apply hker
    rw [map_sub, map_zsmul, ha₁, smul_eq_mul, mul_one, sub_self]
  have hRξ : R ≤ ξ := by
    obtain ⟨PR, hPR, hReq⟩ := hR
    intro x hx
    rw [hReq] at hx
    obtain ⟨c, s, hs, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hPR).1 hx
    refine (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).2 ⟨c, s, fun hsP => ?_, rfl⟩
    have hsu : IsUnitIn R (s : K) := by rw [hReq]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hs
    have : IsUnit (⟨s, hAR s.2⟩ : R) := (NormalAffineChart.isUnitIn_iff_isUnit _).1 hsu
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ hsP this)
  have hmax : ∀ h ∈ ξ, ¬ IsUnitIn ξ h → h ∈ nonunitMonomialIdeal ξ e Q := by
    intro h hh hhu
    obtain ⟨c, s, hs, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).1 hh
    have hcP : c ∈ P := by by_contra hc; exact hhu (NormalAffineChart.isUnitIn_localizationAt_div hP hc hs)
    have hcI : (c : K) ∈ spanIn ξ (faceComplementMonomials Q e φ) := LocalToricChart.spanIn_subset_of_le hRξ _ (coe_mem_spanIn_of_mem_span hcP)
    have hsub : spanIn ξ (faceComplementMonomials Q e φ) ⊆ nonunitMonomialIdeal ξ e Q := by
      unfold nonunitMonomialIdeal spanIn
      refine Submodule.span_mono ?_
      rintro f ⟨a, ha, haF, rfl⟩
      exact ⟨a, ha, rfl, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hξA ha, hnon a ha (fun h0 => haF ⟨ha, h0⟩)⟩
    have hsinv : (s : K)⁻¹ ∈ ξ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hs).2.2
    have := Submodule.smul_mem (Submodule.span ξ {f | ∃ q ∈ Q, f = unitMonomial e q ∧ f ∈ nonUnitsIn ξ})
      (⟨_, hsinv⟩ : ↥ξ) (hsub hcI)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    unfold nonunitMonomialIdeal spanIn
    rwa [div_eq_inv_mul]
  have hgξ : unitMonomial e a₁ ∈ ξ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hξA ha₁Q
  have hg0 : unitMonomial e a₁ ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_ne_zero e a₁
  have hgu : ¬ IsUnitIn ξ (unitMonomial e a₁) := hnon a₁ ha₁Q (by rw [ha₁]; exact one_ne_zero)
  have hαu : IsUnitIn ξ (unitMonomial e α) := hunit α T.αmem hφα
  have hfr := isChartPoint_and_exists_eq_div_of_isNormalVariety hV (hAV hξA)
  have hsnc := hUD ξ hξA hαu
  haveI : IsRegularLocalRing ξ := hSR K (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ hfr.1 hsnc.1
  have hnonspan : ∀ h ∈ ξ, ¬ IsUnitIn ξ h → h ∈ spanIn ξ {unitMonomial e a₁} := by
    intro h hh hhu
    have h1 := hmax h hh hhu
    unfold nonunitMonomialIdeal at h1
    unfold spanIn at h1 ⊢
    refine Submodule.span_le.2 ?_ h1
    rintro f ⟨q, hq, rfl, hqn⟩
    have hφq : 1 ≤ φ q := by
      have h0 := hφ.1 q hq
      rcases h0.eq_or_lt with h | h
      · exact absurd (hunit q hq h.symm) hqn.2
      · omega
    refine LocalToricChart.mem_spanIn_singleton.2 ⟨unitMonomial e q / unitMonomial e a₁ ^ (φ q) * unitMonomial e a₁ ^ (φ q - 1),
      ξ.mul_mem (hU4 q).1 (zpow_mem_of_nonneg hgξ (by omega)), ?_⟩
    rw [mul_assoc, ← zpow_add_one₀ hg0, sub_add_cancel, div_mul_cancel₀ _ (zpow_ne_zero _ hg0)]
  have hpos := fun x (hx : x ∈ ξ) (hx0 : x ≠ 0) => exists_nonneg_isUnitIn_div_zpow_of_le_spanIn hgξ hg0 hgu hnonspan hx hx0
  have hall := fun y (hy : y ≠ 0) => exists_isUnitIn_div_zpow_of_ne_zero hfr.2 hg0 hpos hy
  have hβ : φ β ≠ 0 := by
    obtain ⟨n, hn⟩ := T.βint.2 a₁ ha₁Q
    have := hφ.1 _ hn
    rw [map_sub, map_nsmul, ha₁] at this
    intro h0; rw [h0] at this; simp at this
  have hβξ : unitMonomial e β ∈ ξ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hξA T.βint.1
  have hβu := hnon β T.βint.1 hβ
  have hπξ := subset_of_radicalIn_eq_radicalIn_singleton hgξ hall hβξ hβu (hrad ξ hξA)
  have hgM : unitMonomial e a₁ ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_boundaryMonoid T hξA (hrad ξ hξA) hπξ ha₁Q
  have hgood : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ := by obtain ⟨C, -⟩ := hsnc.1; exact ⟨C⟩
  refine ⟨P, ξ, hP, rfl, fun c hc => coe_mem_spanIn_of_mem_span hc, hRξ, isBoundaryComponent_of_mem_boundaryMonoid hgξ hg0 hgu hall hgM hgood,
    fun a => LocalToricChart.ord_eq_of_isUnitIn_div_zpow (isMonomialGenerator_of_mem_boundaryMonoid hgξ hgu hall hgM) (hU4 a), hnon⟩

theorem exists_isFacetFunctional_of_mem_components (hB : ChartAxioms k) (hVar : VarietyProperties k) (hSR : IsRegularLocalRingOfSnc k) (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {V : PointSpace k K}
    (hV : IsNormalVariety V) (hAV : spec A ⊆ V) {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)}
    (hBd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β)
    (hU : ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) {R : Subalgebra k K}
    (hR : R ∈ spec A)
    (hFC : ∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
      φ α = 0 → ∃ (P : Ideal A) (ξ : Subalgebra k K), P.IsPrime ∧ ξ = localizationAt A P ∧
        (∀ c : A, c ∈ P → (c : K) ∈ spanIn R (faceComplementMonomials Q e φ)) ∧ R ≤ ξ ∧ IsBoundaryComponent (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ ∧
        (∀ a, ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧ (∀ a ∈ Q, φ a ≠ 0 → ¬ IsUnitIn ξ (unitMonomial e a)))
    (ξ : Subalgebra k K) (hξ : ξ ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R) (h1 : (1 : K) ∈ π ξ) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧
      (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧ (∀ a, ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧
      φ α = 0 := by
  have hξA : ξ ∈ spec A := ToricLogChart.BoundaryOrder.mem_spec_of_le_of_mem hB hVar hV hR (hAV hR) hξ.1 hξ.2.1
  have hRξ : R ≤ ξ := hξ.2.1
  have hαξ : IsUnitIn ξ (unitMonomial e α) := by
    rw [(hBd ξ hξA).1] at h1
    obtain ⟨w, hw, hw1⟩ := mem_spanIn_singleton_iff.1 h1
    have h0 := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_ne_zero e α
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hξA T.αmem, h0, ?_⟩
    have : (unitMonomial e α)⁻¹ = w := by rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right hw1.symm]
    rw [this]; exact hw
  have hfr := isChartPoint_and_exists_eq_div_of_isNormalVariety hV hξ.1
  have : IsRegularLocalRing ξ := hSR K (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ hfr.1 (hU ξ hξA hαξ).1
  obtain ⟨g, hg⟩ := LocalToricChart.exists_isMonomialGenerator hξ.2.2
  have hπξ : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D ξ ⊆ ξ := fun x hx => (hg.1.2.2 hx).1
  have hgξ : g ∈ ξ := hg.1.1
  have hg0 := LocalToricChart.ne_zero_of_isMonomialGenerator hg
  have hQξ : ∀ q ∈ Q, unitMonomial e q ∈ ξ := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hξA hq
  let Uξ : Set (Fin r → ℤ) := {a | IsUnitIn ξ (unitMonomial e a)}
  have hex : ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ ∀ u ∈ Q, u ∈ Uξ → φ u = 0 := by
    by_contra hno
    obtain ⟨a₁, ha₁, a₂, ha₂, hU₂, heq⟩ := convexDualityForFaces r Q Uξ T.toric
      (by simp only [Uξ, Set.mem_setOf_eq, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_zero]; exact isUnitIn_one ξ)
      (fun a ha b hb => by
        simp only [Uξ, Set.mem_setOf_eq, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_add]; exact isUnitIn_mul_iff (hQξ a ha) (hQξ b hb))
      (-β) (fun φ hφ hφU => absurd ⟨φ, hφ, hφU⟩ hno)
    have ha₂' : a₂ = a₁ + β := by
      rw [← sub_eq_zero, show a₂ - (a₁ + β) = -(a₁ - a₂) - β by abel, ← heq]; abel
    have hβu : IsUnitIn ξ (unitMonomial e β) := by
      have h2 : IsUnitIn ξ (unitMonomial e a₁ * unitMonomial e β) := by rw [← Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_add, ← ha₂']; exact hU₂
      exact LocalToricChart.isUnitIn_right_of_isUnitIn_mul (hQξ a₁ ha₁) (hQξ β T.βint.1) h2
    have h1r : (1 : K) ∈ radicalIn ξ (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D ξ) := by
      rw [(hBd ξ hξA).2]
      exact ⟨ξ.one_mem, 1, mem_spanIn_singleton_iff.2 ⟨(unitMonomial e β)⁻¹, hβu.2.2, by rw [pow_one, inv_mul_cancel₀ hβu.2.1]⟩⟩
    obtain ⟨-, n, hn⟩ := h1r
    have hg1 : (1 : K) ^ n ∈ radicalIn ξ {g} := LocalToricChart.spanIn_subset_radicalIn hg.1.2.2 hn
    exact hg.2.1 (LocalToricChart.isUnitIn_of_mem_radicalIn hgξ hg1 (LocalToricChart.isUnitIn_pow (isUnitIn_one ξ) n))
  obtain ⟨φG, hφG, hφGU⟩ := hex
  have hφGR : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φG a = 0 := fun a ha hu => hφGU a ha (LocalToricChart.isUnitIn_mono hRξ hu)
  have hφGα : φG α = 0 := hφGU α T.αmem hαξ
  obtain ⟨P, ξG, hP, hξGeq, hPspan, hRG, hcG, hordG, hnonG⟩ := hFC φG hφG hφGR hφGα
  obtain ⟨Pξ, hPξ, hξeq⟩ := id hξA
  have hsub : P ≤ Pξ := by
    intro c hc
    rw [NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hPξ, ← hξeq]
    refine not_isUnitIn_of_mem_spanIn_nonUnitsIn ?_ (LocalToricChart.spanIn_subset_of_le hRξ _ (hPspan c hc))
    rintro f ⟨a, ha, haF, rfl⟩
    exact ⟨hQξ a ha, fun hu => haF ⟨ha, hφGU a ha hu⟩⟩
  have hle : ξ ≤ ξG := by
    rw [hξeq, hξGeq]
    intro x hx
    obtain ⟨c, s, hs, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hPξ).1 hx
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).2 ⟨c, s, fun h => hs (hsub h), rfl⟩
  have hgG : ¬ IsUnitIn ξG g := by
    obtain ⟨a₁, ha₁, h1⟩ := hφG.2.1
    have hm : unitMonomial e a₁ ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_boundaryMonoid T hξA (hBd ξ hξA).2 hπξ ha₁
    obtain ⟨n, hn⟩ := hg.2.2 _ hm
    intro hgu
    apply hnonG a₁ ha₁ (by rw [h1]; exact one_ne_zero)
    have : unitMonomial e a₁ = unitMonomial e a₁ / g ^ n * g ^ n := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hg0)]
    rw [this]; exact LocalToricChart.isUnitIn_mul (LocalToricChart.isUnitIn_mono hle hn) (LocalToricChart.isUnitIn_pow hgu n)
  have hspan : spanIn ξ (nonUnitsIn ξ ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ) ⊆ spanIn ξ {g} := by
    unfold spanIn
    refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    intro y hy
    obtain ⟨j, hj⟩ := hg.2.2 y hy.2
    rcases j with _ | j
    · rw [pow_zero, div_one] at hj; exact absurd hj hy.1.2
    · exact LocalToricChart.mem_spanIn_singleton.2 ⟨y / g ^ (j + 1) * g ^ j, ξ.mul_mem hj.1 (ξ.pow_mem hgξ j),
        by rw [mul_assoc, ← pow_succ, div_mul_cancel₀ _ (pow_ne_zero _ hg0)]⟩
  have hsup : Pξ ≤ P := by
    intro c hc
    have hcn : ¬ IsUnitIn ξ c := by rw [hξeq]; exact (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hPξ c).1 hc
    obtain ⟨-, n, hn⟩ := hξ.2.2.1.2 ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.le_of_mem_spec hξA c.2, hcn⟩
    obtain ⟨w, hw, hcw⟩ := LocalToricChart.mem_spanIn_singleton.1 (hspan hn)
    rw [NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP, ← hξGeq]
    intro hu
    apply hgG
    have h2 : IsUnitIn ξG ((c : K) ^ n) := LocalToricChart.isUnitIn_pow hu n
    rw [hcw] at h2
    exact LocalToricChart.isUnitIn_right_of_isUnitIn_mul (hle hw) (hle hgξ) h2
  have heqξ : ξ = ξG := by rw [hξeq, hξGeq, le_antisymm hsup hsub]
  exact ⟨φG, hφG, hφGR, fun a => by rw [heqξ]; exact hordG a, hφGα⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets
