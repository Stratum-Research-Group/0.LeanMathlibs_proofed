import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FacetsAndBoundaryComponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {p : ℕ}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem faceComplementMonomials_subset_nonUnitsIn_and_radicalIn (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {π' : IdealSheaf k K} {ξ : Subalgebra k K} (hξA : ξ ∈ spec A)
    (hradξ : radicalIn ξ (π' ξ) = radicalIn ξ {unitMonomial e β}) (hc : IsBoundaryComponent π' ξ) {φ : (Fin r → ℤ) →+ ℤ}
    (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ) (hord : ∀ a, ord π' ξ (unitMonomial e a) = φ a) :
    faceComplementMonomials Q e φ ⊆ nonUnitsIn ξ ∧ nonUnitsIn ξ ⊆ radicalIn ξ (faceComplementMonomials Q e φ) := by
  obtain ⟨g, hg⟩ := LocalToricChart.exists_isMonomialGenerator hc
  have hπξ : π' ξ ⊆ ξ := fun x hx => (hg.1.2.2 hx).1
  have hg0 := LocalToricChart.ne_zero_of_isMonomialGenerator hg
  refine ⟨?_, ?_⟩
  · rintro f ⟨a, ha, haF, rfl⟩
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hξA ha, fun hu => haF ⟨ha, ?_⟩⟩
    rw [← hord a]
    exact LocalToricChart.ord_eq_of_isUnitIn_div_zpow (n := 0) hg (by rw [zpow_zero, div_one]; exact hu)
  · obtain ⟨a₁, ha₁Q, ha₁⟩ := hφ.2.1
    have hm := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_boundaryMonoid T hξA hradξ hπξ ha₁Q
    obtain ⟨n, hn⟩ := hg.2.2 _ hm
    have hn1 : (n : ℤ) = 1 := by
      rw [← ha₁, ← hord a₁]
      exact (LocalToricChart.ord_eq_of_isUnitIn_div_zpow (n := (n : ℤ)) hg (by rw [zpow_natCast]; exact hn)).symm
    have hn1' : n = 1 := by exact_mod_cast hn1
    rw [hn1', pow_one] at hn
    have hppe : unitMonomial e a₁ ∈ faceComplementMonomials Q e φ :=
      ⟨a₁, ha₁Q, fun h => by have h2 := h.2; rw [ha₁] at h2; exact one_ne_zero h2, rfl⟩
    have hgsp : g ∈ spanIn ξ (faceComplementMonomials Q e φ) := by
      have h2 := Submodule.smul_mem (Submodule.span ξ (faceComplementMonomials Q e φ)) (⟨_, hn.2.2⟩ : ξ)
        (Submodule.subset_span hppe)
      rw [Subalgebra.smul_def, smul_eq_mul] at h2
      have h3 : (unitMonomial e a₁ / g)⁻¹ * unitMonomial e a₁ = g := by
        have := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_ne_zero e a₁
        field_simp
      unfold spanIn
      rw [← h3]
      exact h2
    intro x hx
    obtain ⟨-, k', hk⟩ := hc.1.2 hx
    refine ⟨hx.1, k', ?_⟩
    have hspan : spanIn ξ (nonUnitsIn ξ ∩ boundaryMonoid π' ξ) ⊆ spanIn ξ (faceComplementMonomials Q e φ) := by
      unfold spanIn
      refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
      intro y hy
      obtain ⟨j, hj⟩ := hg.2.2 y hy.2
      rcases j with _ | j
      · rw [pow_zero, div_one] at hj
        exact absurd hj hy.1.2
      · have h3 : y = y / g ^ (j + 1) * g ^ j * g := by
          rw [mul_assoc, ← pow_succ, div_mul_cancel₀ _ (pow_ne_zero _ hg0)]
        have h4 := Submodule.smul_mem (Submodule.span ξ (faceComplementMonomials Q e φ))
          (⟨_, ξ.mul_mem hj.1 (ξ.pow_mem hg.1.1 j)⟩ : ξ) hgsp
        rw [Subalgebra.smul_def, smul_eq_mul] at h4
        rw [SetLike.mem_coe, h3]
        exact h4
    exact hspan hk

theorem eq_of_ord_eq_isFacetFunctional (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {π' : IdealSheaf k K} {R ξ₁ ξ₂ : Subalgebra k K} (hR : R ∈ spec A)
    (h₁A : ξ₁ ∈ spec A) (h₂A : ξ₂ ∈ spec A) (hrad₁ : radicalIn ξ₁ (π' ξ₁) = radicalIn ξ₁ {unitMonomial e β})
    (hrad₂ : radicalIn ξ₂ (π' ξ₂) = radicalIn ξ₂ {unitMonomial e β}) (hR₁ : R ≤ ξ₁) (hR₂ : R ≤ ξ₂) (hc₁ : IsBoundaryComponent π' ξ₁)
    (hc₂ : IsBoundaryComponent π' ξ₂) {φ : (Fin r → ℤ) →+ ℤ} (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    (hord₁ : ∀ a, ord π' ξ₁ (unitMonomial e a) = φ a) (hord₂ : ∀ a, ord π' ξ₂ (unitMonomial e a) = φ a)
    (hI : (Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e φ}).IsPrime) : ξ₁ = ξ₂ := by
  have hGR : faceComplementMonomials Q e φ ⊆ R := by
    rintro f ⟨a, ha, -, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hR ha
  obtain ⟨hG₁, hS₁⟩ := faceComplementMonomials_subset_nonUnitsIn_and_radicalIn T h₁A hrad₁ hc₁ hφ hord₁
  obtain ⟨hG₂, hS₂⟩ := faceComplementMonomials_subset_nonUnitsIn_and_radicalIn T h₂A hrad₂ hc₂ hφ hord₂
  apply NormalAffineChart.eq_of_mem_spec_of_isUnitIn_iff h₁A h₂A
  intro x
  rw [isUnitIn_iff_not_mem_span hR h₁A hR₁ hGR hI hG₁ hS₁ x, isUnitIn_iff_not_mem_span hR h₂A hR₂ hGR hI hG₂ hS₂ x]

theorem exists_eq_sub_of_ord_nonneg (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {R : Subalgebra k K} (hR : R ∈ spec A) {V : PointSpace k K}
    {π' : IdealSheaf k K}
    (h2 : ∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
      ∃ ξ ∈ components V π' R, ∀ a, ord π' ξ (unitMonomial e a) = φ a)
    (a : Fin r → ℤ) (ha : ∀ ξ ∈ components V π' R, 0 ≤ ord π' ξ (unitMonomial e a)) :
    ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, IsUnitIn R (unitMonomial e a₂) ∧ a = a₁ - a₂ := by
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_mem_of_mem_spec T hR hq
  obtain ⟨a₁, ha₁, a₂, ha₂, hU, rfl⟩ := convexDualityForFaces r Q {a | IsUnitIn R (unitMonomial e a)} T.toric
    (by simp only [Set.mem_ofPred_eq, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_zero]; exact isUnitIn_one R)
    (fun a ha b hb => by simp only [Set.mem_ofPred_eq, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.unitMonomial_add]; exact isUnitIn_mul_iff (hQR a ha) (hQR b hb)) a
    (fun φ hφ hφU => by
      obtain ⟨ξ, hξ, hord⟩ := h2 φ hφ (fun u hu huU => hφU u hu huU)
      rw [← hord a]
      exact ha ξ hξ)
  exact ⟨a₁, ha₁, a₂, ha₂, hU, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets
