import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.KrullDimOfMonomialQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

section
variable {B : Type*} [CommRing B]

theorem D_unit_zpow_mem_span (u : Bˣ) (n : ℤ) :
    D ℤ B ((u ^ n : Bˣ) : B) ∈ Submodule.span B {D ℤ B (u : B)} := by
  have hpos : ∀ m : ℕ, D ℤ B ((u : B) ^ m) ∈ Submodule.span B {D ℤ B (u : B)} := by
    intro m
    rw [Derivation.leibniz_pow]
    exact Submodule.smul_of_tower_mem _ m (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hinv : D ℤ B ((u⁻¹ : Bˣ) : B) ∈ Submodule.span B {D ℤ B (u : B)} := by
    have h1 : D ℤ B ((u : B) * ((u⁻¹ : Bˣ) : B)) = 0 := by
      rw [Units.mul_inv, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h1
    have h2 : D ℤ B ((u⁻¹ : Bˣ) : B) =
        -(((u⁻¹ : Bˣ) : B) * ((u⁻¹ : Bˣ) : B)) • D ℤ B (u : B) := by
      have h3 : (u : B) • D ℤ B ((u⁻¹ : Bˣ) : B) =
          -(((u⁻¹ : Bˣ) : B) • D ℤ B (u : B)) := eq_neg_of_add_eq_zero_left h1
      have h4 := congrArg (fun ω => ((u⁻¹ : Bˣ) : B) • ω) h3
      simp only [smul_smul, Units.inv_mul, one_smul, smul_neg] at h4
      rw [h4, neg_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact hpos m
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Derivation.leibniz_pow]
    exact Submodule.smul_of_tower_mem _ m (Submodule.smul_mem _ _ hinv)

theorem D_prod_zpow_mem_span {ι : Type*} (s : Finset ι) (u : ι → Bˣ) (n : ι → ℤ) :
    D ℤ B ((∏ i ∈ s, u i ^ n i : Bˣ) : B) ∈
      Submodule.span B (Set.range fun i => D ℤ B (u i : B)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Units.val_mul, Derivation.leibniz]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ ?_)
    exact Submodule.span_mono (by rintro _ h; rw [Set.mem_singleton_iff.1 h]; exact ⟨i, rfl⟩)
      (D_unit_zpow_mem_span (u i) (n i))

end

theorem exists_nat_eq_of_add_eq_coe (Dm : WithBot ℕ∞) (d N : ℕ)
    (h : Dm + (d : WithBot ℕ∞) = (N : WithBot ℕ∞)) :
    ∃ m : ℕ, Dm = (m : WithBot ℕ∞) ∧ m + d = N := by
  induction Dm using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h (by norm_cast; simp)
    | coe m =>
      refine ⟨m, rfl, ?_⟩
      exact_mod_cast h

theorem nonUnitsIn_eq_image_maximalIdeal {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    (R : Subalgebra Λ K) [IsLocalRing R] :
    nonUnitsIn R = Subtype.val '' (maximalIdeal R : Set R) := by
  ext v
  constructor
  · rintro ⟨hv, hnu⟩
    exact ⟨⟨v, hv⟩, LogRegularWeightFiltration.mem_maximalIdeal_of_mem_nonUnitsIn ⟨hv, hnu⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, LogRegularWeightFiltration.not_isUnitIn_of_mem_maximalIdeal hz⟩

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
