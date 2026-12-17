import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.FacetPrimeBoundaryComponent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents (unitMonomial_add unitMonomial_zero unitMonomial_ne_zero unitMonomial_neg unitMonomial_nsmul mem_spanIn_singleton_iff
  radicalIn_singleton_subset_of_pow_eq_mul le_of_mem_spec unitMonomial_sub LogRegularOfDVR logRegularOfDVR exists_isUnitIn_div_zpow isChartPoint_and_exists_eq_div_of_isNormalVariety exists_nonneg_isUnitIn_div_zpow_of_nonunits_mem_span not_isUnitIn_of_mem_spanIn_nonUnitsIn)

universe u
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.BoundaryComponentsFacets

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem exists_isFacet_of_mem_components_of_one_not_mem (hB : ChartAxioms k) (hVar : VarietyProperties k) (T : IsMonomialChart A Q e α β) {π : IdealSheaf k K} {m : ℕ}
    {D : Fin m → Set (Subalgebra k K)} {V : PointSpace k K} (hV : IsNormalVariety V) (hAV : spec A ⊆ V)
    (hBd : IsBoundaryCompatibleChart π D A e α β) {R : Subalgebra k K} (hR : R ∈ spec A) (ξ : Subalgebra k K)
    (hξ : ξ ∈ components V (boundaryIdealWithDivisors π D) R) (h1 : (1 : K) ∉ π ξ) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧
      (∀ a, ord (boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧ φ α ≠ 0 := by
  have hξA : ξ ∈ spec A := ToricLogChart.BoundaryOrder.mem_spec_of_le_of_mem hB hVar hV hR (hAV hR) hξ.1 hξ.2.1
  have hαξ : unitMonomial e α ∈ nonUnitsIn ξ := by
    refine ⟨unitMonomial_mem_of_mem_spec T hξA T.αmem, fun hu => h1 ?_⟩
    rw [(hBd ξ hξA).1]
    exact mem_spanIn_singleton_iff.2 ⟨(unitMonomial e α)⁻¹, hu.2.2, by rw [inv_mul_cancel₀ hu.2.1]⟩
  exact exists_isFacetFunctional_ord_of_isBoundaryComponent T hξA hαξ (hBd ξ hξA).2 hξ.2.1 hξ.2.2

theorem exists_isFacet_of_mem_components_of_one_mem (hB : ChartAxioms k) (hVar : VarietyProperties k) (hSR : IsRegularLocalRingOfSnc k) (T : IsMonomialChart A Q e α β) {π : IdealSheaf k K} {m : ℕ}
    {D : Fin m → Set (Subalgebra k K)} {V : PointSpace k K} (hV : IsNormalVariety V) (hAV : spec A ⊆ V)
    (hBd : IsBoundaryCompatibleChart π D A e α β) (hU : ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsSncWithDivisors π D R) {R : Subalgebra k K}
    (hR : R ∈ spec A) (hαR : unitMonomial e α ∈ nonUnitsIn R) (ξ : Subalgebra k K)
    (hξ : ξ ∈ components V (boundaryIdealWithDivisors π D) R) (h1 : (1 : K) ∈ π ξ) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧
      (∀ a, ord (boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧ φ α = 0 := by
  have hξA : ξ ∈ spec A := ToricLogChart.BoundaryOrder.mem_spec_of_le_of_mem hB hVar hV hR (hAV hR) hξ.1 hξ.2.1
  have hRξ : R ≤ ξ := hξ.2.1
  have hαξ : IsUnitIn ξ (unitMonomial e α) := by
    rw [(hBd ξ hξA).1] at h1
    obtain ⟨w, hw, hw1⟩ := mem_spanIn_singleton_iff.1 h1
    have h0 := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.unitMonomial_ne_zero e α
    refine ⟨unitMonomial_mem_of_mem_spec T hξA T.αmem, h0, ?_⟩
    have : (unitMonomial e α)⁻¹ = w := by rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right hw1.symm]
    rw [this]; exact hw
  have hfr := isChartPoint_and_exists_eq_div_of_isNormalVariety hV hξ.1
  have : IsRegularLocalRing ξ := hSR K (boundaryIdealWithDivisors π D) ξ hfr.1 (hU ξ hξA hαξ).1
  obtain ⟨g, hg⟩ := LocalToricChart.exists_isMonomialGenerator hξ.2.2
  have hπξ : boundaryIdealWithDivisors π D ξ ⊆ ξ := fun x hx => (hg.1.2.2 hx).1
  have hgξ : g ∈ ξ := hg.1.1
  have hg0 := LocalToricChart.ne_zero_of_isMonomialGenerator hg
  have hQξ : ∀ q ∈ Q, unitMonomial e q ∈ ξ := fun q hq => unitMonomial_mem_of_mem_spec T hξA hq
  let Uξ : Set (Fin r → ℤ) := {a | IsUnitIn ξ (unitMonomial e a)}
  have hex : ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ ∀ u ∈ Q, u ∈ Uξ → φ u = 0 := by
    by_contra hno
    obtain ⟨a₁, ha₁, a₂, ha₂, hU₂, heq⟩ := convexDualityForFaces r Q Uξ T.toric
      (by simp only [Uξ, Set.mem_setOf_eq, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.unitMonomial_zero]; exact isUnitIn_one ξ)
      (fun a ha b hb => by
        simp only [Uξ, Set.mem_setOf_eq, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.unitMonomial_add]; exact isUnitIn_mul_iff (hQξ a ha) (hQξ b hb))
      (-β) (fun φ hφ hφU => absurd ⟨φ, hφ, hφU⟩ hno)
    have ha₂' : a₂ = a₁ + β := by
      rw [← sub_eq_zero, show a₂ - (a₁ + β) = -(a₁ - a₂) - β by abel, ← heq]; abel
    have hβu : IsUnitIn ξ (unitMonomial e β) := by
      have h2 : IsUnitIn ξ (unitMonomial e a₁ * unitMonomial e β) := by rw [← Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.unitMonomial_add, ← ha₂']; exact hU₂
      exact LocalToricChart.isUnitIn_right_of_isUnitIn_mul (hQξ a₁ ha₁) (hQξ β T.βint.1) h2
    have h1r : (1 : K) ∈ radicalIn ξ (boundaryIdealWithDivisors π D ξ) := by
      rw [(hBd ξ hξA).2]
      exact ⟨ξ.one_mem, 1, mem_spanIn_singleton_iff.2 ⟨(unitMonomial e β)⁻¹, hβu.2.2, by rw [pow_one, inv_mul_cancel₀ hβu.2.1]⟩⟩
    obtain ⟨-, n, hn⟩ := h1r
    have hg1 : (1 : K) ^ n ∈ radicalIn ξ {g} := LocalToricChart.spanIn_subset_radicalIn hg.1.2.2 hn
    exact hg.2.1 (LocalToricChart.isUnitIn_of_mem_radicalIn hgξ hg1 (LocalToricChart.isUnitIn_pow (isUnitIn_one ξ) n))
  obtain ⟨φG, hφG, hφGU⟩ := hex
  have hφGR : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φG a = 0 := fun a ha hu => hφGU a ha (LocalToricChart.isUnitIn_mono hRξ hu)
  have hφGα : φG α = 0 := hφGU α T.αmem hαξ
  obtain ⟨P, ξG, hP, hξGeq, hPspan, hRG, hcG, hordG, hnonG⟩ :=
    exists_prime_isBoundaryComponent_withDivisors_of_isFacetFunctional hSR T hV hAV hBd hU hR hαR hφG hφGR hφGα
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
    have hm : unitMonomial e a₁ ∈ boundaryMonoid (boundaryIdealWithDivisors π D) ξ := unitMonomial_mem_monomials_of_rad_eq T hξA (hBd ξ hξA).2 hπξ ha₁
    obtain ⟨n, hn⟩ := hg.2.2 _ hm
    intro hgu
    apply hnonG a₁ ha₁ (by rw [h1]; exact one_ne_zero)
    have : unitMonomial e a₁ = unitMonomial e a₁ / g ^ n * g ^ n := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hg0)]
    rw [this]; exact LocalToricChart.isUnitIn_mul (LocalToricChart.isUnitIn_mono hle hn) (LocalToricChart.isUnitIn_pow hgu n)
  have hspan : spanIn ξ (nonUnitsIn ξ ∩ boundaryMonoid (boundaryIdealWithDivisors π D) ξ) ⊆ spanIn ξ {g} := by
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
    obtain ⟨-, n, hn⟩ := hξ.2.2.1.2 ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.le_of_mem_spec hξA c.2, hcn⟩
    obtain ⟨w, hw, hcw⟩ := LocalToricChart.mem_spanIn_singleton.1 (hspan hn)
    rw [NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP, ← hξGeq]
    intro hu
    apply hgG
    have h2 : IsUnitIn ξG ((c : K) ^ n) := LocalToricChart.isUnitIn_pow hu n
    rw [hcw] at h2
    exact LocalToricChart.isUnitIn_right_of_isUnitIn_mul (hle hw) (hle hgξ) h2
  have heqξ : ξ = ξG := by rw [hξeq, hξGeq, le_antisymm hsup hsub]
  exact ⟨φG, hφG, hφGR, fun a => by rw [heqξ]; exact hordG a, hφGα⟩

theorem components_eq_facets (hB : ChartAxioms k) (hVar : VarietyProperties k) (hSR : IsRegularLocalRingOfSnc k) (T : IsMonomialChart A Q e α β) {π : IdealSheaf k K}
    {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {V : PointSpace k K} (hV : IsNormalVariety V) (hAV : spec A ⊆ V)
    (hBd : IsBoundaryCompatibleChart π D A e α β) (hU : ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsSncWithDivisors π D R) {R : Subalgebra k K}
    (hR : R ∈ spec A) (hαR : unitMonomial e α ∈ nonUnitsIn R) :
    (∀ ξ ∈ components V (boundaryIdealWithDivisors π D) R, ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧
      (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧ (∀ a, ord (boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧
      ((1 : K) ∉ π ξ ↔ φ α ≠ 0)) ∧
    (∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
      ∃ ξ ∈ components V (boundaryIdealWithDivisors π D) R, ∀ a, ord (boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) := by
  refine ⟨fun ξ hξ => ?_, fun φ hφ hφR => ?_⟩
  · by_cases h1 : (1 : K) ∈ π ξ
    · obtain ⟨φ, h1', h2', h3', h4'⟩ := exists_isFacet_of_mem_components_of_one_mem hB hVar hSR T hV hAV hBd hU hR hαR ξ hξ h1
      exact ⟨φ, h1', h2', h3', by simp [h1, h4']⟩
    · obtain ⟨φ, h1', h2', h3', h4'⟩ := exists_isFacet_of_mem_components_of_one_not_mem hB hVar T hV hAV hBd hR ξ hξ h1
      exact ⟨φ, h1', h2', h3', by simp [h1, h4']⟩
  · by_cases hφα : φ α = 0
    · obtain ⟨P, ξ, hP, rfl, -, hRξ, hc, hord, -⟩ := exists_prime_isBoundaryComponent_withDivisors_of_isFacetFunctional hSR T hV hAV hBd hU hR hαR hφ hφR hφα
      exact ⟨_, ⟨hAV ⟨P, hP, rfl⟩, hRξ, hc⟩, hord⟩
    · obtain ⟨ξ, hξA, hRξ, hc, hord⟩ :=
        exists_isBoundaryComponent_ord_eq_of_isFacetFunctional (logRegularOfDVR k) T hV hAV (fun R' h => (hBd R' h).2) hR hαR hφ hφR hφα
      exact ⟨ξ, ⟨hAV hξA, hRξ, hc⟩, hord⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.BoundaryComponentsFacets

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

theorem components_eq_facets_of_chartMonomialProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hM : ChartMonomialProperties Λ) : ComponentsEqFacets Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hB K _ _ _ π m D V A r Q e α β hnu hV hAV T hBd hU R hR hαR _
  have : IsNoetherianRing Λ := hB.noeth
  have hBa : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hVar : VarietyProperties Λ := varietyProperties_of_gradingProperties Λ hBa (gradingProperties_of_chartAxioms Λ hBa)
  exact BoundaryComponentsFacets.components_eq_facets hBa hVar (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRingOfSnc Λ)
    ⟨T.toric, T.αmem, T.βint, T.emem,
      fun R' hR' hα' => hM p κ red ee m₀ sb t ph hB K A Q e α β hnu T R' hR' hα'⟩ hV hAV hBd hU hR hαR

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
