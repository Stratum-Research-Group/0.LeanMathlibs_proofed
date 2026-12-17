import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FacetFunctional
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ConvexDualityForFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.BoundaryComponentOrders
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee mm : ℕ} {sb : Fin ee → Λ} {tt : Fin mm → Λ} {ph : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

theorem exists_component_ord_unitMonomial_eq_facet (hM : ToricChartMonomialProperties Λ) (hTG : ToricChartIsLogRegular Λ) (hB : FrobeniusLiftBase Λ p κ red sb tt ph) (hnu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {π : IdealSheaf Λ K}
    (hrad : ∀ R' ∈ spec A, radicalIn R' (π R') = radicalIn R' {unitMonomial e α}) {R : Subalgebra Λ K} (hR : R ∈ spec A)
    {φ : (Fin r → ℤ) →+ ℤ} (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    (hφR : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) :
    ∃ ξ, ξ ∈ spec A ∧ R ≤ ξ ∧ IsBoundaryComponent π ξ ∧ ∀ a, ord π ξ (unitMonomial e a) = φ a := by
  classical
  have hAR := le_of_mem_spec hR
  let I : Ideal R := Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e φ}
  have hI : I.IsPrime := toricChartFaceIdealIsPrime_of_monomialProperties Λ hM p κ red ee mm sb tt ph hB K A Q e α hnu T R hR (faceOfFunctional Q φ)
    (faceOfFunctional_le φ) (mem_faceOfFunctional_of_add_mem hφ.1) (fun a ha hu => ⟨ha, hφR a ha hu⟩)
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
  have hIiff : ∀ a (ha : a ∈ Q), ((⟨unitMonomial e a, hAR (T.emem a ha)⟩ : R) ∈ I ↔ φ a ≠ 0) := by
    intro a ha
    constructor
    · intro hmem h0
      have h1 := coe_mem_spanIn_of_mem_span hmem
      rw [hset] at h1
      obtain ⟨b, hb, hbu, hab⟩ := ((hM p κ red ee mm sb tt ph hB K A Q e α hnu T R hR).2.2.2.1 E hEid a ha).1 h1
      exact hab.2 ⟨hab.1, by rw [map_add, h0, hφR b hb hbu, add_zero]⟩
    · intro h0
      exact Ideal.subset_span ⟨a, ha, fun h => h0 h.2, rfl⟩
  have hnon : ∀ a ∈ Q, φ a ≠ 0 → ¬ IsUnitIn ξ (unitMonomial e a) := fun a ha h =>
    (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP ⟨_, T.emem a ha⟩).1 ((hIiff a ha).2 h)
  have hunit : ∀ a ∈ Q, φ a = 0 → IsUnitIn ξ (unitMonomial e a) := fun a ha h =>
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt (b := ⟨_, T.emem a ha⟩) (fun hm => (hIiff a ha).1 hm h)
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
      exact ⟨a, ha, rfl, le_of_mem_spec hξA (T.emem a ha), hnon a ha (fun h0 => haF ⟨ha, h0⟩)⟩
    have hsinv : (s : K)⁻¹ ∈ ξ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hs).2.2
    have := Submodule.smul_mem (Submodule.span ξ {f | ∃ q ∈ Q, f = unitMonomial e q ∧ f ∈ nonUnitsIn ξ})
      (⟨_, hsinv⟩ : ↥ξ) (hsub hcI)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    unfold nonunitMonomialIdeal spanIn
    rwa [div_eq_inv_mul]
  have hgξ : unitMonomial e a₁ ∈ ξ := le_of_mem_spec hξA (T.emem a₁ ha₁Q)
  have hg0 : unitMonomial e a₁ ≠ 0 := unitMonomial_ne_zero e a₁
  have hgu : ¬ IsUnitIn ξ (unitMonomial e a₁) := hnon a₁ ha₁Q (by rw [ha₁]; exact one_ne_zero)
  have hpos := fun x hx hx0 => exists_nonneg_isUnitIn_div_pow hM hB hnu T hξA hφ.1 hgξ hU4 hmax (x := x) hx hx0
  have hall := fun y (hy : y ≠ 0) => exists_isUnitIn_div_zpow hA hξA hg0 hpos hy
  have hα : φ α ≠ 0 := by
    obtain ⟨n, hn⟩ := T.αint.2 a₁ ha₁Q
    have := hφ.1 _ hn
    rw [map_sub, map_nsmul, ha₁] at this
    intro h0; rw [h0] at this; simp at this
  have hαξ : unitMonomial e α ∈ ξ := le_of_mem_spec hξA (T.emem α T.αint.1)
  have hαu := hnon α T.αint.1 hα
  have hπξ := subset_of_radicalIn_eq_radicalIn_singleton hgξ hall hαξ hαu (hrad ξ hξA)
  have hgM : unitMonomial e a₁ ∈ boundaryMonoid π ξ := unitMonomial_mem_monomials_of_radical_eq T hξA (hrad ξ hξA) hπξ ha₁Q
  have hgood : IsLogRegular π ξ := by
    obtain ⟨C, -⟩ := hTG p κ red ee mm sb tt ph hB K π A Q e α hnu T hrad ξ hξA ⟨hαξ, hαu⟩
    exact ⟨C⟩
  exact ⟨ξ, hξA, hRξ, isBoundaryComponent_of_mem_boundaryMonoid hgξ hg0 hgu hall hgM hgood,
    fun a => LocalToricChart.ord_eq_of_isUnitIn_div_zpow (isMonomialGenerator_of_mem_boundaryMonoid hgξ hgu hall hgM) (hU4 a)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.BoundaryComponentOrders

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.BoundaryComponentOrders

universe u

theorem toricChartComponents_of_monomial_logRegular (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hM : ToricChartMonomialProperties Λ) (hTG : ToricChartIsLogRegular Λ) :
    ToricChartComponentsAreFacets Λ := by
  intro p _ κ _ _ red ee mm sb tt ph hB K _ _ _ π V A r Q e α hnu hV hA T hrad hAV R hR
  have : IsNoetherianRing Λ := hB.noeth
  have hBa : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hVar : VarietyProperties Λ := varietyProperties_of_gradingProperties Λ hBa (gradingProperties_of_chartAxioms Λ hBa)
  have hspec : ∀ ξ ∈ components V π R, ξ ∈ spec A := fun ξ hξ =>
    ToricLogChart.BoundaryOrder.mem_spec_of_le_of_mem hBa hVar hV hR (hAV hR) hξ.1 hξ.2.1
  have h2 : ∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
      ∃ ξ ∈ components V π R, ∀ a, ord π ξ (unitMonomial e a) = φ a := fun φ hφ hφR => by
    obtain ⟨ξ, hξA, hRξ, hc, hord⟩ := exists_component_ord_unitMonomial_eq_facet hM hTG hB hnu T hA hrad hR hφ hφR
    exact ⟨ξ, ⟨hAV hξA, hRξ, hc⟩, hord⟩
  refine ⟨fun ξ hξ => exists_isFacetFunctional_ord_unitMonomial_eq hM hB hnu T (hspec ξ hξ) (hrad ξ (hspec ξ hξ)) hξ.2.1 hξ.2.2, h2,
    fun ξ₁ h₁ ξ₂ h₂ heq => eq_of_ord_unitMonomial_eq hM hB hnu T hR (hspec ξ₁ h₁) (hspec ξ₂ h₂) (hrad ξ₁ (hspec ξ₁ h₁))
      (hrad ξ₂ (hspec ξ₂ h₂)) h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2 heq, fun a ha => ?_⟩
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.BoundaryComponentOrders.unitMonomial_mem_of_mem_spec T hR hq
  obtain ⟨a₁, ha₁, a₂, ha₂, hU, rfl⟩ := convexDualityForFaces r Q {a | IsUnitIn R (unitMonomial e a)} T.toric
    (by simp only [Set.mem_setOf_eq, unitMonomial_zero]; exact isUnitIn_one R)
    (fun a ha b hb => by simp only [Set.mem_setOf_eq, unitMonomial_add]; exact isUnitIn_mul_iff (hQR a ha) (hQR b hb)) a
    (fun φ hφ hφU => by
      obtain ⟨ξ, hξ, hord⟩ := h2 φ hφ (fun u hu huU => hφU u hu huU)
      rw [← hord a]; exact ha ξ hξ)
  exact ⟨a₁, ha₁, a₂, ha₂, hU, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
