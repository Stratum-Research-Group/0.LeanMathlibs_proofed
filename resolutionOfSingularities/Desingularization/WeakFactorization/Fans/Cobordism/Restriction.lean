import Desingularization.WeakFactorization.Fans.Cobordism.RationalProjection
import Desingularization.WeakFactorization.Fans.Cobordism.Hypotheses
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

private theorem restrictsOverCones_coeff_aux {d : ℕ} {s₀ t : Finset (Fin d → ℤ)}
    (hli : LinearIndependent ℚ fun (v : ((s₀ : Set (Fin d → ℤ)))) => toRatVec (v : Fin d → ℤ)) {ι : Type*} (S : Finset ι)
    (c : ι → ℚ) (f : ι → Fin d → ℚ) (hc : ∀ i, 0 ≤ c i) (hf : ∀ i ∈ S, f i ∈ rationalCone s₀)
    (hsum : ∑ i ∈ S, c i • f i ∈ rationalCone (s₀ ∩ t)) :
    ∀ i ∈ S, 0 < c i → f i ∈ rationalCone (s₀ ∩ t) := by
  have hex : ∀ i, ∃ a : (Fin d → ℤ) → ℚ, (∀ u, 0 ≤ a u) ∧
      (i ∈ S → f i = ∑ u ∈ s₀, a u • toRatVec u) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨a, ha, he⟩ := mem_cone_iff'.1 (hf i hi)
      exact ⟨a, ha, fun _ => he⟩
    · exact ⟨0, fun _ => le_refl _, fun h => absurd h hi⟩
  choose a ha he using hex
  obtain ⟨b, -, hbe⟩ := mem_cone_iff'.1 hsum
  have h0 : ∑ i ∈ S, c i • f i = ∑ i ∈ S, c i • ∑ u ∈ s₀, a i u • toRatVec u :=
    Finset.sum_congr rfl (fun i hi => by rw [he i hi])
  have h1 : ∑ i ∈ S, c i • f i = ∑ u ∈ s₀, (∑ i ∈ S, c i * a i u) • toRatVec u := by
    rw [h0]
    simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h2 : ∑ i ∈ S, c i • f i =
      ∑ u ∈ s₀, (if u ∈ s₀ ∩ t then b u else 0) • toRatVec u :=
    hbe.trans (sum_smul_toRatVec_eq_sum_ite Finset.inter_subset_left b)
  have hcoef := coeffs_eq_of_linearIndependent' hli (h1.symm.trans h2)
  intro i hi hci
  rw [he i hi]
  apply sum_mem_cone'
  intro u hu
  by_cases hut : u ∈ t
  · exact smul_mem_cone' (ha i u) (toRatVec_mem_cone' (Finset.mem_inter.2 ⟨hu, hut⟩))
  · have hz := hcoef u hu
    rw [if_neg (fun h => hut (Finset.mem_inter.1 h).2)] at hz
    have hm : c i * a i u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hc j) (ha j u))).1 hz i hi
    have hau : a i u = 0 := by
      rcases mul_eq_zero.1 hm with h | h
      · exact absurd h hci.ne'
      · exact h
    rw [hau, zero_smul]
    exact zero_mem_cone' _

theorem restrictsOverCones : RestrictsOverCones := by
  intro m Δ₀ Δ' ψ _hH σ hσ ρ₀ hρ₀ x hx hpx
  obtain ⟨σ₀, P, Q, hadm, rfl⟩ := mem_cobordismCones_iff'.1 hσ
  obtain ⟨c, hc, hxe⟩ := mem_cone_iff'.1 hx
  have hσ₀ : σ₀ ∈ Δ₀.cones := hadm.1
  have hgen : ∀ v ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ),
      projRat (toRatVec v) ∈ rationalCone σ₀ := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      rw [projRat_toRatVec_lowerVertex]
      exact toRatVec_mem_cone' (hadm.2.1 hp)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
      rw [projRat_toRatVec_upperVertex]
      exact hadm.2.2.2.1 (toRatVec_mem_cone' hq)
  have hy : projRat x ∈ rationalCone (σ₀ ∩ ρ₀) := by
    rw [← Δ₀.cone_inter σ₀ hσ₀ ρ₀ hρ₀]
    exact ⟨image_projRat_cone_subset_of_forall hgen ⟨x, hx, rfl⟩, hpx⟩
  have hsum : projRat x = ∑ v ∈ P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ),
      c v • projRat (toRatVec v) := by
    rw [hxe, projRat_sum']
    simp_rw [projRat_smul']
  have hkey := restrictsOverCones_coeff_aux (linearIndependent_of_mem_cones' Δ₀ hσ₀) _ c
    (fun v => projRat (toRatVec v)) hc hgen (by rw [← hsum]; exact hy)
  have hsub : (P.filter (fun p => 0 < c (lowerVertex p))).image lowerVertex ∪
      (Q.filter (fun q => 0 < c (upperVertex Δ₀ Δ' ψ q))).image (upperVertex Δ₀ Δ' ψ) ⊆
      P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) :=
    Finset.union_subset_union (Finset.image_subset_image (Finset.filter_subset _ _))
      (Finset.image_subset_image (Finset.filter_subset _ _))
  have hpos : ∀ v ∈ (P.filter (fun p => 0 < c (lowerVertex p))).image lowerVertex ∪
      (Q.filter (fun q => 0 < c (upperVertex Δ₀ Δ' ψ q))).image (upperVertex Δ₀ Δ' ψ),
      0 < c v := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_filter.1 hp).2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_filter.1 hq).2
  refine ⟨_, hsub, ?_, ?_, ?_⟩
  · exact mem_cobordismCones_iff'.2 ⟨σ₀, _, _,
      admissibleFacePair_mono' hadm (Finset.filter_subset _ _) (Finset.filter_subset _ _), rfl⟩
  · refine image_projRat_cone_subset_of_forall (fun v hv => ?_)
    exact cone_mono' Finset.inter_subset_right (hkey v (hsub hv) (hpos v hv))
  · refine mem_cone_iff'.2 ⟨c, hc, ?_⟩
    rw [hxe]
    refine (Finset.sum_subset hsub (fun v hv hnv => ?_)).symm
    have hcv : c v = 0 := by
      refine le_antisymm (not_lt.1 (fun hlt => hnv ?_)) (hc v)
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hlt⟩))
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, hlt⟩))
    rw [hcv, zero_smul]

end Desingularization.WeakFactorization.Fans.Cobordism
