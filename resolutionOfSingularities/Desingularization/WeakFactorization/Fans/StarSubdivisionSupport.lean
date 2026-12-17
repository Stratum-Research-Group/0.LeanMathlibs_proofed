import Desingularization.WeakFactorization.Fans.ConeCoefficients
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {d : ℕ}

private theorem cone_zero_mem' (t : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone t := by
  refine ⟨fun _ => 0, fun _ => le_refl _, ?_⟩
  simp

private theorem cone_add_mem' {t : Finset (Fin d → ℤ)} {x y : Fin d → ℚ} (hx : x ∈ rationalCone t)
    (hy : y ∈ rationalCone t) : x + y ∈ rationalCone t := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  refine ⟨fun v => c v + c' v, fun v => add_nonneg (hc v) (hc' v), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib]

private theorem cone_smul_mem' {t : Finset (Fin d → ℤ)} {a : ℚ} (ha : 0 ≤ a) {x : Fin d → ℚ}
    (hx : x ∈ rationalCone t) : a • x ∈ rationalCone t := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun v => a * c v, fun v => mul_nonneg ha (hc v), ?_⟩
  simp only [Finset.smul_sum, smul_smul]

theorem cone_subset_of_cast_mem {s t : Finset (Fin d → ℤ)} (h : ∀ u ∈ s, toRatVec u ∈ rationalCone t) : rationalCone s ⊆ rationalCone t := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := hx
  refine Finset.sum_induction _ (fun z => z ∈ rationalCone t) (fun _ _ h1 h2 => cone_add_mem' h1 h2)
    (cone_zero_mem' t) ?_
  intro u hu
  exact cone_smul_mem' (hc u) (h u hu)

theorem exists_cone_of_mem_starCones {C : Finset (Finset (Fin d → ℤ))} {τ σ' : Finset (Fin d → ℤ)} {v : Fin d → ℤ}
    (hv : InRelativeInterior τ v) (h : σ' ∈ starCones C τ v) : ∃ σ ∈ C, rationalCone σ' ⊆ rationalCone σ ∧ σ' ⊆ insert v σ := by
  unfold starCones at h
  rcases Finset.mem_union.1 h with h | h
  · exact ⟨σ', (Finset.mem_filter.1 h).1, subset_refl _, Finset.subset_insert v σ'⟩
  · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hρC, -, hρτ⟩ := Finset.mem_filter.1 hρ
    refine ⟨ρ ∪ τ, hρτ, ?_, Finset.insert_subset_insert v Finset.subset_union_left⟩
    refine cone_subset_of_cast_mem ?_
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact cone_subset_of_cast_mem (fun w hw => cast_mem_cone_self (Finset.mem_union_right ρ hw)) hv.mem_cone
    · exact cast_mem_cone_self (Finset.mem_union_left τ hu)

theorem IsStarSubdivision.exists_cone_superset {S S' : SimplicialFan d} {τ : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (h : IsStarSubdivision S' S τ v)
    {σ' : Finset (Fin d → ℤ)} (hσ' : σ' ∈ S'.cones) : ∃ σ ∈ S.cones, rationalCone σ' ⊆ rationalCone σ ∧ σ' ⊆ insert v σ := by
  obtain ⟨-, -, -, hv, hS'⟩ := h
  rw [hS'] at hσ'
  exact exists_cone_of_mem_starCones hv hσ'

theorem exists_mem_starCones_of_mem_cone {S : SimplicialFan d} {τ σ : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hτ : τ ∈ S.cones)
    (hne : τ.Nonempty) (hv : InRelativeInterior τ v) (hσ : σ ∈ S.cones) (hts : τ ⊆ σ) {x : Fin d → ℚ} (hx : x ∈ rationalCone σ) :
    ∃ σ' ∈ starCones S.cones τ v, x ∈ rationalCone σ' := by
  obtain ⟨a, ha, -, hxa⟩ := exists_cone_coefficients hx
  obtain ⟨b, hb, hbv⟩ := hv
  obtain ⟨u0, hu0τ, hmin⟩ := Finset.exists_min_image τ (fun u => a u / b u) hne
  have hb0 : b u0 ≠ 0 := (hb u0 hu0τ).ne'
  have ht0 : 0 ≤ a u0 / b u0 := div_nonneg (ha u0) (hb u0 hu0τ).le
  have hvσ : toRatVec v = ∑ u ∈ σ, (if u ∈ τ then b u else 0) • toRatVec u := by
    calc toRatVec v = ∑ u ∈ τ, b u • toRatVec u := hbv
      _ = ∑ u ∈ τ, (if u ∈ τ then b u else 0) • toRatVec u :=
          Finset.sum_congr rfl (fun u hu => by rw [if_pos hu])
      _ = ∑ u ∈ σ, (if u ∈ τ then b u else 0) • toRatVec u :=
          Finset.sum_subset hts (fun u _ hu => by rw [if_neg hu, zero_smul])
  have hxs : x = (a u0 / b u0) • toRatVec v
      + ∑ u ∈ σ, (a u - a u0 / b u0 * (if u ∈ τ then b u else 0)) • toRatVec u := by
    rw [hxa, hvσ, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  refine ⟨insert v (σ.erase u0), ?_, ?_⟩
  · unfold starCones
    apply Finset.mem_union_right
    apply Finset.mem_image_of_mem
    rw [Finset.mem_filter]
    refine ⟨S.subset_mem σ hσ _ (Finset.erase_subset _ _), ?_, ?_⟩
    · intro h
      have h0 := h hu0τ
      simp at h0
    · have hU : σ.erase u0 ∪ τ = σ := by
        ext w
        constructor
        · intro hw
          rcases Finset.mem_union.1 hw with h | h
          · exact Finset.mem_of_mem_erase h
          · exact hts h
        · intro hw
          by_cases hw0 : w = u0
          · rw [hw0]
            exact Finset.mem_union_right _ hu0τ
          · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hw0, hw⟩)
      rw [hU]
      exact hσ
  · rw [hxs]
    refine cone_add_mem' (cone_smul_mem' ht0 (cast_mem_cone_self (Finset.mem_insert_self v _))) ?_
    refine Finset.sum_induction _ (fun z => z ∈ rationalCone (insert v (σ.erase u0)))
      (fun _ _ h1 h2 => cone_add_mem' h1 h2) (cone_zero_mem' _) ?_
    intro u hu
    by_cases hu0 : u = u0
    · have hc0 : a u - a u0 / b u0 * (if u ∈ τ then b u else 0) = 0 := by
        rw [hu0, if_pos hu0τ, div_mul_eq_mul_div, mul_div_assoc, div_self hb0, mul_one, sub_self]
      show (a u - a u0 / b u0 * (if u ∈ τ then b u else 0)) • toRatVec u ∈ _
      rw [hc0, zero_smul]
      exact cone_zero_mem' _
    · have hcn : 0 ≤ a u - a u0 / b u0 * (if u ∈ τ then b u else 0) := by
        by_cases huτ : u ∈ τ
        · rw [if_pos huτ, sub_nonneg]
          have hm : a u0 / b u0 ≤ a u / b u := hmin u huτ
          calc a u0 / b u0 * b u ≤ a u / b u * b u := mul_le_mul_of_nonneg_right hm (hb u huτ).le
            _ = a u := by rw [div_mul_eq_mul_div, mul_div_assoc, div_self (hb u huτ).ne', mul_one]
        · rw [if_neg huτ, mul_zero, sub_zero]
          exact ha u
      exact cone_smul_mem' hcn (cast_mem_cone_self (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hu0, hu⟩)))

theorem starSubdivision_support : StarSubdivisionSupport := by
  intro d S S' τ v h
  ext x
  simp only [SimplicialFan.support, Set.mem_iUnion]
  constructor
  · rintro ⟨σ', hσ', hx⟩
    obtain ⟨σ, hσ, hsub, -⟩ := h.exists_cone_superset hσ'
    exact ⟨σ, hσ, hsub hx⟩
  · rintro ⟨σ, hσ, hx⟩
    obtain ⟨hτ, hne, -, hv, hS'⟩ := h
    rw [hS']
    by_cases hts : τ ⊆ σ
    · obtain ⟨σ', hσ', hx'⟩ := exists_mem_starCones_of_mem_cone hτ hne hv hσ hts hx
      exact ⟨σ', hσ', hx'⟩
    · refine ⟨σ, ?_, hx⟩
      unfold starCones
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hσ, hts⟩)

theorem starSubdivision_preserves_convexProjection : StarSubdivisionPreservesConvexProjection := by
  intro m S S' τ v h hS σ' hσ' x hx y hy hxy
  obtain ⟨σ, hσ, hsub, -⟩ := h.exists_cone_superset hσ'
  exact hS σ hσ x (hsub hx) y (hsub hy) hxy

end Desingularization.WeakFactorization.Fans
