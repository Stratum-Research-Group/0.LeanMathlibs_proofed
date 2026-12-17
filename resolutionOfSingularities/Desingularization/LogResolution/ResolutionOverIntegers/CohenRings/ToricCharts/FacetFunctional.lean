import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.UnitMonomialOrder
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.BoundaryComponentOrders
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee mm : ℕ} {sb : Fin ee → Λ} {tt : Fin mm → Λ} {ph : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

theorem exists_isFacetFunctional_ord_unitMonomial_eq (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κ red sb tt ph) (hnu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) {π : IdealSheaf Λ K} {R ξ : Subalgebra Λ K} (hξA : ξ ∈ spec A)
    (hradξ : radicalIn ξ (π ξ) = radicalIn ξ {unitMonomial e α}) (hRξ : R ≤ ξ) (hc : IsBoundaryComponent π ξ) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧
      ∀ a, ord π ξ (unitMonomial e a) = φ a := by
  obtain ⟨g, hg⟩ := LocalToricChart.exists_isMonomialGenerator hc
  have hπξ : π ξ ⊆ ξ := fun x hx => (hg.1.2.2 hx).1
  have hg0 := LocalToricChart.ne_zero_of_isMonomialGenerator hg
  have hU := isUnitIn_unitMonomial_div_pow_ord T hξA hradξ hg
  have h0 : ∀ a, IsUnitIn ξ (unitMonomial e a) → ord π ξ (unitMonomial e a) = 0 := fun a ha =>
    LocalToricChart.ord_eq_of_isUnitIn_div_zpow (n := 0) hg (by rw [zpow_zero, div_one]; exact ha)
  have hadd : ∀ a b, ord π ξ (unitMonomial e (a + b)) = ord π ξ (unitMonomial e a) + ord π ξ (unitMonomial e b) := fun a b => by
    apply LocalToricChart.ord_eq_of_isUnitIn_div_zpow hg
    have h := LocalToricChart.isUnitIn_mul (hU a) (hU b)
    rwa [show unitMonomial e a / g ^ ord π ξ (unitMonomial e a) * (unitMonomial e b / g ^ ord π ξ (unitMonomial e b)) =
      unitMonomial e (a + b) / g ^ (ord π ξ (unitMonomial e a) + ord π ξ (unitMonomial e b)) by
        rw [unitMonomial_add, zpow_add₀ hg0]; field_simp] at h
  refine ⟨AddMonoidHom.mk' (fun a => ord π ξ (unitMonomial e a)) hadd, ⟨fun a ha => ?_, ?_, fun b hb => ?_⟩,
    fun a _ hu => h0 a (LocalToricChart.isUnitIn_mono hRξ hu), fun a => rfl⟩
  · obtain ⟨n, -, hord⟩ := LocalToricChart.exists_ord_eq_of_mem_boundaryMonoid hg (unitMonomial_mem_monomials_of_radical_eq T hξA hradξ hπξ ha)
    show 0 ≤ ord π ξ (unitMonomial e a)
    rw [hord]; exact Int.natCast_nonneg n
  · obtain ⟨q, hq, u, hu, hgu⟩ := exists_eq_isUnitIn_mul_unitMonomial hM hB hnu T hξA hradξ hg.1
    refine ⟨q, hq, ?_⟩
    show ord π ξ (unitMonomial e q) = 1
    apply LocalToricChart.ord_eq_of_isUnitIn_div_zpow hg
    have : unitMonomial e q / g ^ (1 : ℤ) = u⁻¹ := by
      rw [zpow_one, hgu]; have := hu.2.1; have := unitMonomial_ne_zero e q; field_simp
    rw [this]; exact LocalToricChart.isUnitIn_inv hu
  · change ord π ξ (unitMonomial e b) = 0 at hb
    have hub : IsUnitIn ξ (unitMonomial e b) := by have := hU b; rwa [hb, zpow_zero, div_one] at this
    obtain ⟨d, hd, b', hb', hud, hub', rfl⟩ := exists_mem_sub_of_isUnitIn_unitMonomial hM hB hnu T hξA hub
    exact ⟨d, hd, b', hb', h0 d hud, h0 b' hub', rfl⟩

theorem isUnitIn_iff_and_nonUnitsIn_subset_radicalIn (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κ red sb tt ph) (hnu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) {π : IdealSheaf Λ K} {ξ : Subalgebra Λ K} (hξA : ξ ∈ spec A)
    (hradξ : radicalIn ξ (π ξ) = radicalIn ξ {unitMonomial e α}) (hc : IsBoundaryComponent π ξ) {φ : (Fin r → ℤ) →+ ℤ}
    (hord : ∀ a, ord π ξ (unitMonomial e a) = φ a) :
    (∀ a ∈ Q, (IsUnitIn ξ (unitMonomial e a) ↔ φ a = 0)) ∧ faceComplementMonomials Q e φ ⊆ nonUnitsIn ξ ∧ nonUnitsIn ξ ⊆ radicalIn ξ (faceComplementMonomials Q e φ) := by
  obtain ⟨g, hg⟩ := LocalToricChart.exists_isMonomialGenerator hc
  have hU : ∀ a ∈ Q, (IsUnitIn ξ (unitMonomial e a) ↔ φ a = 0) := fun a _ => by
    constructor
    · intro hu; rw [← hord a]; exact LocalToricChart.ord_eq_of_isUnitIn_div_zpow (n := 0) hg (by rw [zpow_zero, div_one]; exact hu)
    · intro h0; have := isUnitIn_unitMonomial_div_pow_ord T hξA hradξ hg a; rwa [hord a, h0, zpow_zero, div_one] at this
  have hG : faceComplementMonomials Q e φ ⊆ nonUnitsIn ξ := by
    rintro f ⟨a, ha, haF, rfl⟩
    refine ⟨unitMonomial_mem_of_mem_spec T hξA ha, fun hu => haF ⟨ha, (hU a ha).1 hu⟩⟩
  refine ⟨hU, hG, fun f hf => ?_⟩
  obtain ⟨hfξ, n, hn⟩ := hc.1.2 hf
  refine ⟨hfξ, n, ?_⟩
  refine (Submodule.span_le.2 ?_) hn
  rintro m ⟨hmN, hmM⟩
  obtain ⟨q, hq, u, hu, rfl⟩ := exists_eq_isUnitIn_mul_unitMonomial hM hB hnu T hξA hradξ hmM
  have hqF : q ∉ faceOfFunctional Q φ := fun hqF => hmN.2 (LocalToricChart.isUnitIn_mul hu ((hU q hq).2 hqF.2))
  exact Submodule.smul_mem _ (⟨u, hu.1⟩ : ξ) (Submodule.subset_span ⟨q, hq, hqF, rfl⟩)

theorem eq_of_ord_unitMonomial_eq (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κ red sb tt ph) (hnu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) {π : IdealSheaf Λ K} {R ξ₁ ξ₂ : Subalgebra Λ K} (hR : R ∈ spec A)
    (h₁A : ξ₁ ∈ spec A) (h₂A : ξ₂ ∈ spec A) (hrad₁ : radicalIn ξ₁ (π ξ₁) = radicalIn ξ₁ {unitMonomial e α})
    (hrad₂ : radicalIn ξ₂ (π ξ₂) = radicalIn ξ₂ {unitMonomial e α}) (hR₁ : R ≤ ξ₁) (hR₂ : R ≤ ξ₂) (hc₁ : IsBoundaryComponent π ξ₁)
    (hc₂ : IsBoundaryComponent π ξ₂) (heq : ∀ a, ord π ξ₁ (unitMonomial e a) = ord π ξ₂ (unitMonomial e a)) : ξ₁ = ξ₂ := by
  obtain ⟨φ, hφ, hφR, hord₁⟩ := exists_isFacetFunctional_ord_unitMonomial_eq hM hB hnu T h₁A hrad₁ hR₁ hc₁
  have hord₂ : ∀ a, ord π ξ₂ (unitMonomial e a) = φ a := fun a => (heq a).symm.trans (hord₁ a)
  have hI := toricChartFaceIdealIsPrime_of_monomialProperties Λ hM p κ red ee mm sb tt ph hB K A Q e α hnu T R hR (faceOfFunctional Q φ)
    (faceOfFunctional_le φ) (mem_faceOfFunctional_of_add_mem hφ.1) (fun a ha hu => ⟨ha, hφR a ha hu⟩)
  have hFaceComplementSubset : faceComplementMonomials Q e φ ⊆ R := by rintro f ⟨a, ha, -, rfl⟩; exact unitMonomial_mem_of_mem_spec T hR ha
  obtain ⟨-, hG₁, hS₁⟩ := isUnitIn_iff_and_nonUnitsIn_subset_radicalIn hM hB hnu T h₁A hrad₁ hc₁ hord₁
  obtain ⟨-, hG₂, hS₂⟩ := isUnitIn_iff_and_nonUnitsIn_subset_radicalIn hM hB hnu T h₂A hrad₂ hc₂ hord₂
  apply NormalAffineChart.eq_of_mem_spec_of_isUnitIn_iff h₁A h₂A
  intro x
  rw [isUnitIn_iff_not_mem_span hR h₁A hR₁ hFaceComplementSubset hI hG₁ hS₁ x, isUnitIn_iff_not_mem_span hR h₂A hR₂ hFaceComplementSubset hI hG₂ hS₂ x]

theorem exists_nonneg_isUnitIn_div_pow (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κ red sb tt ph) (hnu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) {ξ : Subalgebra Λ K} (hξA : ξ ∈ spec A) {φ : (Fin r → ℤ) →+ ℤ}
    (hφ0 : ∀ q ∈ Q, 0 ≤ φ q) {g : K} (hgξ : g ∈ ξ) (hU4 : ∀ b, IsUnitIn ξ (unitMonomial e b / g ^ (φ b)))
    (hmax : ∀ h ∈ ξ, ¬ IsUnitIn ξ h → h ∈ nonunitMonomialIdeal ξ e Q) {x : K} (hx : x ∈ ξ) (hx0 : x ≠ 0) :
    ∃ n : ℤ, 0 ≤ n ∧ IsUnitIn ξ (x / g ^ n) := by
  classical
  obtain ⟨s, h, hE, hxs⟩ := (hM p κ red ee mm sb tt ph hB K A Q e α hnu T ξ hξA).1 x hx hx0
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hxs; exact hx0 hxs
  obtain ⟨q₀, hq₀s, hmin⟩ := s.exists_min_image φ hne
  have hsing : ∀ q ∈ s, q = q₀ := by
    intro q hq
    refine (hE.2.1 q₀ hq₀s q hq ?_).symm
    have hd : 0 ≤ φ (q - q₀) := by rw [map_sub]; have := hmin q hq; omega
    have : unitMonomial e q / unitMonomial e q₀ = unitMonomial e (q - q₀) / g ^ (φ (q - q₀)) * g ^ (φ (q - q₀)) := by
      rw [unitMonomial_sub]
      by_cases hg0 : g = 0
      · have := (hU4 (q - q₀)).2.1
        rw [hg0] at this
        rcases eq_or_ne (φ (q - q₀)) 0 with h0 | h0
        · simp [h0]
        · exact absurd (by rw [zero_zpow _ h0, div_zero]) this
      · rw [div_mul_cancel₀ _ (zpow_ne_zero _ hg0)]
    rw [this]
    exact ξ.mul_mem (hU4 (q - q₀)).1 (zpow_mem_of_nonneg hgξ hd)
  have hs : s = {q₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hq₀s, hsing⟩
  rw [hs, Finset.sum_singleton] at hxs
  have hhu : IsUnitIn ξ (h q₀) := by
    by_contra hn
    exact (hE.2.2 q₀ hq₀s).2 (hmax _ (hE.2.2 q₀ hq₀s).1 hn)
  refine ⟨φ q₀, hφ0 q₀ (hE.1 hq₀s), ?_⟩
  rw [hxs, mul_comm, mul_div_assoc]
  exact LocalToricChart.isUnitIn_mul hhu (hU4 q₀)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.BoundaryComponentOrders
