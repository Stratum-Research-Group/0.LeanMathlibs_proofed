import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceComplementMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets

theorem exists_eq_dual_of_isFacetFunctional_of_free {r n : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (Fu : Set (Fin r → ℤ)) (t : Fin n → Fin r → ℤ)
    (φs : Fin n → ((Fin r → ℤ) →+ ℤ)) (ht : ∀ i, t i ∈ Q) (hφs : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φs i))
    (hφsF : ∀ i, ∀ q ∈ Q, q ∈ Fu → φs i q = 0) (hδ : ∀ i j, φs i (t j) = if i = j then 1 else 0)
    (hdec : ∀ a ∈ Q, ∃ (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ f₁ ∈ Fu ∧ f₂ ∈ Fu ∧
      a + f₂ = f₁ + ∑ i, c i • t i)
    {φ : (Fin r → ℤ) →+ ℤ} (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ) (hφF : ∀ q ∈ Q, q ∈ Fu → φ q = 0) :
    ∃ i, φ = φs i := by
  classical
  have hval : ∀ f : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, q ∈ Fu → f q = 0) → ∀ a (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ),
      f₁ ∈ Q → f₂ ∈ Q → f₁ ∈ Fu → f₂ ∈ Fu → a + f₂ = f₁ + ∑ i, c i • t i → f a = ∑ i, (c i : ℤ) * f (t i) := by
    intro f hf a c f₁ f₂ h1 h2 h3 h4 h
    have := congrArg f h
    rw [map_add, map_add, hf f₂ h2 h4, hf f₁ h1 h3, map_sum] at this
    have e : ∑ i, f (c i • t i) = ∑ i, (c i : ℤ) * f (t i) :=
      Finset.sum_congr rfl fun i _ => by rw [map_nsmul, nsmul_eq_mul]
    rw [e] at this; linarith
  have hrep : ∀ a ∈ Q, φ a = ∑ j, φ (t j) * φs j a := by
    intro a ha
    obtain ⟨c, f₁, f₂, h1, h2, h3, h4, h⟩ := hdec a ha
    have hc : ∀ j, φs j a = c j := by
      intro j
      rw [hval (φs j) (hφsF j) a c f₁ f₂ h1 h2 h3 h4 h]
      simp only [hδ]
      simp
    rw [hval φ hφF a c f₁ f₂ h1 h2 h3 h4 h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc j, mul_comm]
  have hm0 : ∀ j, 0 ≤ φ (t j) := fun j => hφ.1 _ (ht j)
  obtain ⟨a₁, ha₁, h1⟩ := hφ.2.1
  obtain ⟨i, hi⟩ : ∃ i, φ (t i) ≠ 0 := by
    by_contra hno
    push Not at hno
    rw [hrep a₁ ha₁] at h1
    simp [hno] at h1
  have hzero : ∀ x ∈ Q, φ x = 0 → φs i x = 0 := by
    intro x hx h0
    rw [hrep x hx] at h0
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ φ (t j) * φs j x := fun j _ => mul_nonneg (hm0 j) ((hφs j).1 x hx)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hi
    · exact h
  have hother : ∀ j, j ≠ i → φ (t j) = 0 := by
    intro j hj
    set b := φ (t j) • t i - φ (t i) • t j with hb
    have hb0 : φ b = 0 := by
      rw [hb, map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]; ring
    obtain ⟨x₁, hx₁, x₂, hx₂, h₁, h₂, hbx⟩ := hφ.2.2 b hb0
    have e1 : φs i b = φ (t j) := by
      rw [hb, map_sub, map_zsmul, map_zsmul, hδ i i, hδ i j, if_pos rfl, if_neg (Ne.symm hj)]
      simp
    have e2 : φs i b = 0 := by
      rw [hbx, map_sub, hzero x₁ hx₁ h₁, hzero x₂ hx₂ h₂, sub_zero]
    rw [← e1, e2]
  have hQ : ∀ a ∈ Q, φ a = φ (t i) * φs i a := by
    intro a ha
    rw [hrep a ha, Finset.sum_eq_single i (fun j _ hj => by rw [hother j hj, zero_mul]) (by simp)]
  have hmi : φ (t i) = 1 := by
    have := hQ a₁ ha₁
    rw [h1] at this
    exact Int.eq_one_of_mul_eq_one_right (hm0 i) this.symm
  refine ⟨i, AddMonoidHom.eq_of_eqOn_dense hgen fun a ha => ?_⟩
  rw [hQ a ha, hmi, one_mul]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets
