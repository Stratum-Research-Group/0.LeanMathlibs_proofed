import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonnegUnitQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FacetBoundaryComponent
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem exists_localizationAt_boundaryComponent_of_facet_eq_zero (hM : ChartMonomialExpansionProperties k) (hSR : IsRegularLocalRingOfSnc k) (hp : p.Prime) (hnu : ¬ IsUnit (p : k))
    (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {V : PointSpace k K} (hV : IsNormalVariety V) (hAV : spec A ⊆ V)
    {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} (hBd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β)
    (hUD : ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) {R : Subalgebra k K}
    (hR : R ∈ spec A) (hαR : unitMonomial e α ∈ nonUnitsIn R) {φ : (Fin r → ℤ) →+ ℤ} (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    (hφR : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) (hφα : φ α = 0) :
    ∃ (P : Ideal A) (ξ : Subalgebra k K), P.IsPrime ∧ ξ = localizationAt A P ∧
      (∀ c : A, c ∈ P → (c : K) ∈ spanIn R (faceComplementMonomials Q e φ)) ∧ R ≤ ξ ∧ IsBoundaryComponent (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ ∧
      (∀ a, ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧ (∀ a ∈ Q, φ a ≠ 0 → ¬ IsUnitIn ξ (unitMonomial e a)) := by
  have hrad : ∀ R' ∈ spec A, radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R') = radicalIn R' {unitMonomial e β} :=
    fun R' h => (hBd R' h).2
  classical
  have hAR := le_of_mem_spec hR
  let I : Ideal R := Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e φ}
  have hI : I.IsPrime := isPrime_span_unitMonomial_not_mem_face hM hp hnu T hR hαR (faceOfFunctional Q φ)
    (mem_faceOfFunctional_of_add_mem hφ.1) (fun a ha hu => ⟨ha, hφR a ha hu⟩)
  let P : Ideal A := I.comap (Subalgebra.inclusion hAR)
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  let ξ := localizationAt A P
  have hξA : ξ ∈ spec A := ⟨P, hP, rfl⟩
  let E : Set (Fin r → ℤ) := {a | a ∈ Q ∧ a ∉ faceOfFunctional Q φ}
  have hEid : IsMonoidIdeal Q E :=
    ⟨fun a ha => ha.1, fun a ha b hb => ⟨Q.add_mem ha.1 hb, fun h => ha.2 (mem_faceOfFunctional_of_add_mem hφ.1 a ha.1 b hb h)⟩⟩
  have hset : faceComplementMonomials Q e φ = {f | ∃ q ∈ E, f = unitMonomial e q} := by
    ext f; constructor
    · rintro ⟨q, h1, h2, h3⟩; exact ⟨q, ⟨h1, h2⟩, h3⟩
    · rintro ⟨q, ⟨h1, h2⟩, h3⟩; exact ⟨q, h1, h2, h3⟩
  have hIiff : ∀ a (ha : a ∈ Q), ((⟨unitMonomial e a, hAR (unitMonomial_mem_chart T ha)⟩ : R) ∈ I ↔ φ a ≠ 0) := by
    intro a ha
    constructor
    · intro hmem h0
      have h1 := coe_mem_spanIn_of_mem_span hmem
      rw [hset] at h1
      obtain ⟨b, hb, hbu, hab⟩ := ((hM K A p Q e α β hp hnu T R hR hαR).2.2.2.2.1 E hEid a ha).1 h1
      exact hab.2 ⟨hab.1, by rw [map_add, h0, hφR b hb hbu, add_zero]⟩
    · intro h0
      exact Ideal.subset_span ⟨a, ha, fun h => h0 h.2, rfl⟩
  have hnon : ∀ a ∈ Q, φ a ≠ 0 → ¬ IsUnitIn ξ (unitMonomial e a) := fun a ha h =>
    (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP ⟨_, unitMonomial_mem_chart T ha⟩).1 ((hIiff a ha).2 h)
  have hunit : ∀ a ∈ Q, φ a = 0 → IsUnitIn ξ (unitMonomial e a) := fun a ha h =>
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt (b := ⟨_, unitMonomial_mem_chart T ha⟩) (fun hm => (hIiff a ha).1 hm h)
  have hker : ∀ b, φ b = 0 → IsUnitIn ξ (unitMonomial e b) := by
    intro b hb
    obtain ⟨a₁, ha₁, a₂, ha₂, h₁, h₂, rfl⟩ := hφ.2.2 b hb
    rw [unitMonomial_sub]; exact LocalToricChart.isUnitIn_div (hunit a₁ ha₁ h₁) (hunit a₂ ha₂ h₂)
  obtain ⟨a₁, ha₁Q, ha₁⟩ := hφ.2.1
  have hU4 : ∀ b, IsUnitIn ξ (unitMonomial e b / unitMonomial e a₁ ^ (φ b)) := fun b => by
    rw [← unitMonomial_zsmul, ← unitMonomial_sub]; apply hker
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
      exact ⟨a, ha, rfl, unitMonomial_mem_of_mem_spec T hξA ha, hnon a ha (fun h0 => haF ⟨ha, h0⟩)⟩
    have hsinv : (s : K)⁻¹ ∈ ξ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hs).2.2
    have := Submodule.smul_mem (Submodule.span ξ {f | ∃ q ∈ Q, f = unitMonomial e q ∧ f ∈ nonUnitsIn ξ})
      (⟨_, hsinv⟩ : ↥ξ) (hsub hcI)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    unfold nonunitMonomialIdeal spanIn
    rwa [div_eq_inv_mul]
  have hgξ : unitMonomial e a₁ ∈ ξ := unitMonomial_mem_of_mem_spec T hξA ha₁Q
  have hg0 : unitMonomial e a₁ ≠ 0 := unitMonomial_ne_zero e a₁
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
  have hβξ : unitMonomial e β ∈ ξ := unitMonomial_mem_of_mem_spec T hξA T.βint.1
  have hβu := hnon β T.βint.1 hβ
  have hπξ := subset_of_radicalIn_eq_radicalIn_singleton hgξ hall hβξ hβu (hrad ξ hξA)
  have hgM : unitMonomial e a₁ ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ := unitMonomial_mem_boundaryMonoid T hξA (hrad ξ hξA) hπξ ha₁Q
  have hgood : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) ξ := by obtain ⟨C, -⟩ := hsnc.1; exact ⟨C⟩
  refine ⟨P, ξ, hP, rfl, fun c hc => coe_mem_spanIn_of_mem_span hc, hRξ, isBoundaryComponent_of_mem_boundaryMonoid hgξ hg0 hgu hall hgM hgood,
    fun a => LocalToricChart.ord_eq_of_isUnitIn_div_zpow (isMonomialGenerator_of_mem_boundaryMonoid hgξ hgu hall hgM) (hU4 a), hnon⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
