import Desingularization.WeakFactorization.Fans.PrimitiveVectors
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem mem_closure_projImage_iff {σ : Finset (Fin (m + 1) → ℤ)} {x : Fin m → ℤ} :
    x ∈ AddSubgroup.closure (projImage σ : Set (Fin m → ℤ)) ↔
      ∃ n : (Fin (m + 1) → ℤ) → ℤ, ∑ u ∈ σ, n u • primitivePart (projInt u) = x := by
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ⟨fun v => if v = u then 1 else 0, by simp [ite_smul, hu]⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, by simp [add_smul, Finset.sum_add_distrib]⟩
    | neg y _ hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨-a, by simp [neg_smul, Finset.sum_neg_distrib]⟩
  · rintro ⟨n, rfl⟩
    exact AddSubgroup.sum_mem _ (fun u hu => AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hu))) _)

theorem primitivePart_mem_saturation {σ : Finset (Fin (m + 1) → ℤ)} {u : Fin (m + 1) → ℤ} (hu : u ∈ σ) :
    primitivePart (projInt u) ∈ saturation (projImage σ) := by
  rw [mem_saturation_projImage_iff]
  exact ⟨fun v => if v = u then 1 else 0, by simp [ite_smul, hu]⟩

theorem closure_le_saturation (σ : Finset (Fin (m + 1) → ℤ)) :
    AddSubgroup.closure (projImage σ : Set (Fin m → ℤ)) ≤ saturation (projImage σ) := by
  rw [AddSubgroup.closure_le]
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact primitivePart_mem_saturation hu

private theorem exists_pos_nsmul_mem_closure_of_mem_saturation {σ : Finset (Fin (m + 1) → ℤ)} {x : Fin m → ℤ}
    (hx : x ∈ saturation (projImage σ)) :
    ∃ N : ℕ, 0 < N ∧ (N : ℤ) • x ∈ AddSubgroup.closure (projImage σ : Set (Fin m → ℤ)) := by
  obtain ⟨c, hc⟩ := mem_saturation_projImage_iff.1 hx
  refine ⟨∏ u ∈ σ, (c u).den, Finset.prod_pos (fun u _ => (c u).den_pos), ?_⟩
  have hint : ∀ u ∈ σ, ∃ z : ℤ, ((∏ v ∈ σ, (c v).den : ℕ) : ℚ) * c u = z := by
    intro u hu
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun v => (c v).den) hu
    refine ⟨k * (c u).num, ?_⟩
    rw [hk]
    push_cast
    rw [mul_comm ((c u).den : ℚ) (k : ℚ), mul_assoc, mul_comm ((c u).den : ℚ) (c u), Rat.mul_den_eq_num]
  choose! n hn using hint
  rw [mem_closure_projImage_iff]
  refine ⟨n, toRatVec_injective ?_⟩
  rw [toRatVec_sum, toRatVec_zsmul, ← hc, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [toRatVec_zsmul, ← hn u hu, smul_smul, Int.cast_natCast]

theorem relIndex_ne_zero_of_projectionIndependent {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) :
    (AddSubgroup.closure (projImage σ : Set (Fin m → ℤ))).relIndex (saturation (projImage σ)) ≠ 0 := by
  have hK : Module.Finite ℤ (saturation (projImage σ)) :=
    Module.Finite.of_injective (saturation (projImage σ)).subtype.toIntLinearMap Subtype.val_injective
  have hQ : Module.Finite ℤ (saturation (projImage σ) ⧸
      (AddSubgroup.closure (projImage σ : Set (Fin m → ℤ))).addSubgroupOf (saturation (projImage σ))) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' _).toIntLinearMap (QuotientAddGroup.mk'_surjective _)
  have htor : Module.IsTorsion ℤ (saturation (projImage σ) ⧸
      (AddSubgroup.closure (projImage σ : Set (Fin m → ℤ))).addSubgroupOf (saturation (projImage σ))) := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨N, hN, hNy⟩ := exists_pos_nsmul_mem_closure_of_mem_saturation y.2
      refine ⟨⟨(N : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hN.ne')⟩, ?_⟩
      rw [Submonoid.smul_def, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf]
      simpa using hNy
  have := Module.finite_of_fg_torsion _ htor
  exact AddSubgroup.index_ne_zero_of_finite

private theorem sum_ite_mem_smul_primitivePart {γ γ' : Finset (Fin (m + 1) → ℤ)} (hγ : γ ⊆ γ')
    (c : (Fin (m + 1) → ℤ) → ℚ) :
    ∑ u ∈ γ', (if u ∈ γ then c u else 0) • toRatVec (primitivePart (projInt u)) =
      ∑ u ∈ γ, c u • toRatVec (primitivePart (projInt u)) := by
  have hs := Finset.sum_subset hγ
    (f := fun u => (if u ∈ γ then c u else 0) • toRatVec (primitivePart (projInt u)))
    (fun u _ hu => by simp [hu])
  rw [← hs]
  exact Finset.sum_congr rfl (fun u hu => by simp [hu])

theorem multiplicity_monotone : MultiplicityMonotone := by
  intro m γ γ' hγ h'
  have hi : ProjectionIndependent γ := h'.mono hγ
  unfold projectionMultiplicity
  rw [if_pos hi, if_pos h']
  have hKK : saturation (projImage γ) ≤ saturation (projImage γ') := by
    intro x hx
    obtain ⟨c, hc⟩ := mem_saturation_projImage_iff.1 hx
    exact mem_saturation_projImage_iff.2 ⟨_, (sum_ite_mem_smul_primitivePart hγ c).trans hc⟩
  have hHK : AddSubgroup.closure (projImage γ' : Set (Fin m → ℤ)) ⊓ saturation (projImage γ) =
      AddSubgroup.closure (projImage γ : Set (Fin m → ℤ)) := by
    apply le_antisymm
    · rintro x ⟨hx', hx⟩
      obtain ⟨n, rfl⟩ := mem_closure_projImage_iff.1 hx'
      obtain ⟨c, hc⟩ := mem_saturation_projImage_iff.1 hx
      have hsum : ∑ u ∈ γ', ((n u : ℚ) - (if u ∈ γ then c u else 0)) • toRatVec (primitivePart (projInt u)) = 0 := by
        rw [Finset.sum_congr rfl (fun u _ => sub_smul _ _ _), Finset.sum_sub_distrib,
          sum_ite_mem_smul_primitivePart hγ, hc, toRatVec_sum]
        simp only [toRatVec_zsmul, sub_self]
      have key := h'.coeff_eq_zero hsum
      have hn0 : ∀ u ∈ γ', u ∉ γ → n u = 0 := by
        intro u hu' hu
        have := key u hu'
        rw [if_neg hu, sub_zero] at this
        exact_mod_cast this
      rw [mem_closure_projImage_iff]
      exact ⟨n, Finset.sum_subset hγ (fun u hu' hu => by rw [hn0 u hu' hu, zero_smul])⟩
    · exact le_inf (AddSubgroup.closure_mono (Finset.coe_subset.2 (Finset.image_subset_image hγ)))
        (closure_le_saturation γ)
  rw [← hHK, AddSubgroup.inf_relIndex_right]
  exact AddSubgroup.relIndex_le_of_le_right hKK (relIndex_ne_zero_of_projectionIndependent h')

end Desingularization.WeakFactorization.Fans
