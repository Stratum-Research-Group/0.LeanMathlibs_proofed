import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussExtensionSpanCoefficients
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent MvPolynomial IsLocalRing
universe u

section
variable {A : Type*} [CommRing A] [IsLocalRing A]

def GeneratesMaximalIdealModulo (I : Ideal A) (n : ℕ) : Prop :=
  ∃ z : Fin n → A, (∀ i, z i ∈ maximalIdeal A) ∧ maximalIdeal A ≤ I ⊔ Ideal.span (Set.range z)

theorem exists_generatesMaximalIdealModulo [IsNoetherianRing A] (I : Ideal A) : ∃ n, GeneratesMaximalIdealModulo I n := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (maximalIdeal A))
  refine ⟨n, s, fun i => ?_, ?_⟩
  · rw [← hs]; exact Submodule.subset_span ⟨i, rfl⟩
  · rw [← hs]; exact le_sup_right

theorem generatesMaximalIdealModulo_of_sum_mem_of_isUnit [IsNoetherianRing A] (I : Ideal A) {n : ℕ} (z : Fin (n + 1) → A)
    (hz : ∀ i, z i ∈ maximalIdeal A) (hm : maximalIdeal A ≤ I ⊔ Ideal.span (Set.range z))
    (r : Fin (n + 1) → A) (hr : ∑ i, r i * z i ∈ I ⊔ maximalIdeal A ^ 2) (k0 : Fin (n + 1))
    (hu : IsUnit (r k0)) : GeneratesMaximalIdealModulo I n := by
  let z' : Fin n → A := fun i => z (k0.succAbove i)
  refine ⟨z', fun i => hz _, ?_⟩
  let N : Ideal A := I ⊔ Ideal.span (Set.range z')
  have hz' : ∀ i, z' i ∈ N := fun i => Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  have hk : z k0 ∈ N ⊔ maximalIdeal A • maximalIdeal A := by
    have hsum := Fin.sum_univ_succAbove (fun i => r i * z i) k0
    have h1 : ∑ i, r i * z i ∈ N ⊔ maximalIdeal A • maximalIdeal A := by
      have : I ⊔ maximalIdeal A ^ 2 ≤ N ⊔ maximalIdeal A • maximalIdeal A := by
        rw [smul_eq_mul, ← pow_two]; exact sup_le_sup_right le_sup_left _
      exact this hr
    have h2 : ∑ i : Fin n, r (k0.succAbove i) * z (k0.succAbove i) ∈
        N ⊔ maximalIdeal A • maximalIdeal A :=
      Ideal.mem_sup_left (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hz' i))
    have h3 : r k0 * z k0 ∈ N ⊔ maximalIdeal A • maximalIdeal A := by
      have := Ideal.sub_mem _ h1 h2
      rwa [hsum, add_sub_cancel_right] at this
    have e : z k0 = ((hu.unit⁻¹ : Aˣ) : A) * (r k0 * z k0) := by
      rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [e]; exact Ideal.mul_mem_left _ _ h3
  have hle : maximalIdeal A ≤ N ⊔ maximalIdeal A • maximalIdeal A := by
    refine le_trans hm (sup_le (le_trans le_sup_left le_sup_left) ?_)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases h : i = k0
    · subst h; exact hk
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq h
      exact Ideal.mem_sup_left (hz' i')
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) hle

open Classical in
theorem exists_minimal_generators_maximalIdeal_sup [IsNoetherianRing A] (I : Ideal A) :
    ∃ d, ∃ z : Fin d → A, (∀ i, z i ∈ maximalIdeal A) ∧ maximalIdeal A ≤ I ⊔ Ideal.span (Set.range z) ∧
      ∀ r : Fin d → A, ∑ i, r i * z i ∈ I ⊔ maximalIdeal A ^ 2 → ∀ i, r i ∈ maximalIdeal A := by
  have hex := exists_generatesMaximalIdealModulo I
  obtain ⟨z, hz, hm⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, z, hz, hm, fun r hr i => ?_⟩
  by_contra hi
  have hu : IsUnit (r i) := by
    by_contra h; exact hi ((IsLocalRing.mem_maximalIdeal _).2 h)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  have key : ∀ (d : ℕ) (hd : d = n + 1) (z : Fin d → A) (hz : ∀ i, z i ∈ maximalIdeal A)
      (hm : maximalIdeal A ≤ I ⊔ Ideal.span (Set.range z)) (r : Fin d → A)
      (hr : ∑ i, r i * z i ∈ I ⊔ maximalIdeal A ^ 2) (i : Fin d), IsUnit (r i) → GeneratesMaximalIdealModulo I n := by
    intro d hd z hz hm r hr i hu
    subst hd
    exact generatesMaximalIdealModulo_of_sum_mem_of_isUnit I z hz hm r hr i hu
  have := key _ hn z hz hm r hr i hu
  have h2 := Nat.find_min hex (show n < Nat.find hex by omega)
  exact h2 this

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
