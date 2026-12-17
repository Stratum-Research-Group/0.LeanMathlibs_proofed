import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ResidueRoots
open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem residueSubfield_mono {S T : Subfield Ω} (h : S ≤ T) : residueSubfield S ≤ residueSubfield T := by
  rintro _ ⟨x, hx, h1, rfl⟩
  exact ⟨x, h hx, h1, rfl⟩

theorem exists_residue_eq_sum_monomial_mul_pow (p : ℕ) {K₀ : Subfield Ω} {j : ℕ} (u : Fin j → Ω) (hu : ∀ i, u i ∈ K₀)
    (hu1 : ∀ i, ‖u i‖ ≤ 1) (hp : 0 < p)
    (hpb1 : ∀ x ∈ K₀, ∃ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) ∧
      x = ∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p)
    (hpb2 : ∀ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) → ∀ J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p‖) :
    ∀ x ∈ residueSubfield K₀, ∃ c : (Fin j → Fin p) → residueField Ω, (∀ I, c I ∈ residueSubfield K₀) ∧
      x = ∑ I, (∏ i, residue (u i) ^ (I i : ℕ)) * c I ^ p := by
  rintro _ ⟨x, hx, hx1, rfl⟩
  obtain ⟨a, haK, hxa⟩ := hpb1 x hx
  have ha1 : ∀ I, ‖a I‖ ≤ 1 := fun I => by
    have h1 := hpb2 a haK I
    rw [← hxa] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 (h1.trans hx1)
  have hm1 : ∀ I : Fin j → Fin p, ‖∏ i, u i ^ (I i : ℕ)‖ ≤ 1 := fun I =>
    norm_prod_le_one _ _ fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu1 i)
  have ht1 : ∀ I : Fin j → Fin p, ‖(∏ i, u i ^ (I i : ℕ)) * a I ^ p‖ ≤ 1 := fun I => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hm1 I) (by positivity) (pow_le_one₀ (norm_nonneg _) (ha1 I))
  refine ⟨fun I => residue (a I), fun I => residue_mem_residueSubfield (haK I) (ha1 I), ?_⟩
  rw [hxa, residue_sum _ _ fun I _ => ht1 I]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [residue_mul (hm1 I) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha1 I)),
    residue_pow (ha1 I),
    residue_prod _ _ fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu1 i)]
  congr 1
  exact Finset.prod_congr rfl fun i _ => residue_pow (hu1 i) _

theorem eq_zero_of_residue_sum_monomial_mul_pow_eq_zero (p : ℕ) {K₀ : Subfield Ω} {j : ℕ} (u : Fin j → Ω)
    (hu1 : ∀ i, ‖u i‖ ≤ 1) (hp : 0 < p)
    (hpb2 : ∀ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) → ∀ J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p‖) :
    ∀ c : (Fin j → Fin p) → residueField Ω, (∀ I, c I ∈ residueSubfield K₀) →
      ∑ I, (∏ i, residue (u i) ^ (I i : ℕ)) * c I ^ p = 0 → ∀ I, c I = 0 := by
  intro c hc hsum J
  choose a haK ha1 hac using hc
  have hm1 : ∀ I : Fin j → Fin p, ‖∏ i, u i ^ (I i : ℕ)‖ ≤ 1 := fun I =>
    norm_prod_le_one _ _ fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu1 i)
  have ht1 : ∀ I : Fin j → Fin p, ‖(∏ i, u i ^ (I i : ℕ)) * a I ^ p‖ ≤ 1 := fun I => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hm1 I) (by positivity) (pow_le_one₀ (norm_nonneg _) (ha1 I))
  have hres : residue (∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p) = 0 := by
    rw [residue_sum _ _ fun I _ => ht1 I, ← hsum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [residue_mul (hm1 I) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha1 I)),
      residue_pow (ha1 I),
      residue_prod _ _ fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu1 i),
      hac I]
    congr 1
    exact Finset.prod_congr rfl fun i _ => residue_pow (hu1 i) _
  have hlt := (residue_eq_zero_iff (norm_sum_le_one _ _ fun I _ => ht1 I)).1 hres
  have h2 := (hpb2 a haK J).trans_lt hlt
  have h3 : ‖a J‖ < 1 := by
    by_contra h
    push_neg at h
    have := one_le_pow₀ (n := p) h
    linarith
  rw [← hac J]
  exact (residue_eq_zero_iff (ha1 J)).2 h3

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields
