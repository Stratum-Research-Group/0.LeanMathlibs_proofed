import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPointIdealDescent
import Mathlib.RingTheory.Valuation.LocalSubring
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPolynomialContent
open MvPolynomial
universe u

theorem exists_map_eq_of_coeff_mem_range {K S : Type u} {σ : Type*} [CommRing K] [CommRing S] (f : S →+* K) (P : MvPolynomial σ K)
    (h : ∀ α, P.coeff α ∈ Set.range f) : ∃ Q : MvPolynomial σ S, map f Q = P := by
  have hP : P ∈ Set.range (MvPolynomial.map f) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact h α
  exact hP

variable {K : Type u} [Field K] {σ : Type*}

theorem exists_coeff_ne_zero_forall_coeff_div_mem (V : ValuationSubring K) (A : MvPolynomial σ K) (hA : A ≠ 0) :
    ∃ α0, A.coeff α0 ≠ 0 ∧ ∀ α, A.coeff α / A.coeff α0 ∈ V := by
  classical
  have hne : A.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (fun h => hA (support_eq_empty.1 h))
  obtain ⟨α0, h0, hmax⟩ := A.support.exists_max_image (fun α => V.valuation (A.coeff α)) hne
  have ha0 : A.coeff α0 ≠ 0 := mem_support_iff.1 h0
  refine ⟨α0, ha0, fun α => ?_⟩
  rw [← V.valuation_le_one_iff, map_div₀]
  have hv0 : 0 < V.valuation (A.coeff α0) := by
    rw [zero_lt_iff]; exact (map_ne_zero _).2 ha0
  rw [div_le_one₀ hv0]
  by_cases hα : α ∈ A.support
  · exact hmax α hα
  · rw [notMem_support_iff.1 hα, map_zero]; exact zero_le

theorem exists_map_eq_C_inv_mul_map_residue_ne_zero (V : ValuationSubring K) (A : MvPolynomial σ K) (hA : A ≠ 0) :
    ∃ a0 : K, a0 ≠ 0 ∧ (∀ α, A.coeff α / a0 ∈ V) ∧ ∃ A2 : MvPolynomial σ V, map (algebraMap V K) A2 = C a0⁻¹ * A ∧
      map (IsLocalRing.residue V) A2 ≠ 0 := by
  obtain ⟨α0, ha0, hq⟩ := exists_coeff_ne_zero_forall_coeff_div_mem V A hA
  obtain ⟨A2, hA2⟩ := exists_map_eq_of_coeff_mem_range (algebraMap V K) (C (A.coeff α0)⁻¹ * A) (fun α => by
    rw [coeff_C_mul, inv_mul_eq_div]; exact ⟨⟨_, hq α⟩, rfl⟩)
  refine ⟨A.coeff α0, ha0, hq, A2, hA2, fun h0 => ?_⟩
  have h1 := congrArg (fun P => P.coeff α0) h0
  simp only [coeff_map, MvPolynomial.coeff_zero_apply] at h1
  have hu : IsUnit (A2.coeff α0) := by
    rw [V.valuation_eq_one_iff]
    have h2 := congrArg (fun P => P.coeff α0) hA2
    simp only [coeff_map, coeff_C_mul] at h2
    have h3 : (algebraMap V K) (A2.coeff α0) = ((A2.coeff α0 : V) : K) := rfl
    rw [← h3, h2, inv_mul_cancel₀ ha0, map_one]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu h1

theorem coeff_mul_coeff_div_mem_of_coeff_mul_div_mem (V : ValuationSubring K) (A B : MvPolynomial σ K) (e : K) (he : e ≠ 0)
    (h : ∀ γ, (A * B).coeff γ / e ∈ V) (α β : σ →₀ ℕ) : A.coeff α * B.coeff β / e ∈ V := by
  classical
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  obtain ⟨a0, ha0, hA', A2, hA2, hrA⟩ := exists_map_eq_C_inv_mul_map_residue_ne_zero V A hA
  obtain ⟨c0, hc0, hB', B2, hB2, hrB⟩ := exists_map_eq_C_inv_mul_map_residue_ne_zero V B hB
  have hr : map (IsLocalRing.residue V) (A2 * B2) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hrA hrB
  obtain ⟨γ, hγ⟩ : ∃ γ, (A2 * B2).coeff γ ∉ IsLocalRing.maximalIdeal V := by
    by_contra hn
    push Not at hn
    apply hr
    ext γ
    rw [coeff_map, MvPolynomial.coeff_zero_apply]
    exact (IsLocalRing.residue_eq_zero_iff _).2 (hn γ)
  have hu : IsUnit ((A2 * B2).coeff γ) := by
    by_contra hn; exact hγ ((IsLocalRing.mem_maximalIdeal _).2 hn)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hval : (((A2 * B2).coeff γ : V) : K) = a0⁻¹ * c0⁻¹ * (A * B).coeff γ := by
    have h3 : map (algebraMap V K) (A2 * B2) = MvPolynomial.C (a0⁻¹ * c0⁻¹) * (A * B) := by
      rw [map_mul, hA2, hB2, MvPolynomial.C_mul]; ring
    have h4 := congrArg (fun P => P.coeff γ) h3
    simp only [coeff_map, coeff_C_mul] at h4
    exact h4
  have hw' : ((w : V) : K) * (a0⁻¹ * c0⁻¹ * (A * B).coeff γ) = 1 := by
    rw [← hval, mul_comm]; exact_mod_cast congrArg Subtype.val hw
  have hP : (A * B).coeff γ ≠ 0 := by
    intro h0; rw [h0, mul_zero, mul_zero] at hw'; exact zero_ne_one hw'
  have key : A.coeff α * B.coeff β / e =
      (A.coeff α / a0) * (B.coeff β / c0) * ((w : V) : K) * ((A * B).coeff γ / e) := by
    have hw2 : ((w : V) : K) = a0 * c0 / (A * B).coeff γ := by
      field_simp at hw' ⊢; linear_combination hw'
    rw [hw2]; field_simp
  rw [key]
  exact mul_mem (mul_mem (mul_mem (hA' α) (hB' β)) w.2) (h γ)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPolynomialContent
