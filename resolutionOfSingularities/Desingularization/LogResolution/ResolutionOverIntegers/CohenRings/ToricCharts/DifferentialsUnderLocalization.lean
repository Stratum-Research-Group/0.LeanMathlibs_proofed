import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RecenteredUnitsAndUnitFace
import Mathlib.RingTheory.Henselian
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing KaehlerDifferential

universe u

theorem span_D_map_eq_top_of_span_D_localization {B1 B2 : Type*} [CommRing B1] [CommRing B2] (φ : B1 →+* B2)
    (hφ : ∀ z : B2, ∃ a s : B1, IsUnit (φ s) ∧ z * φ s = φ a) (T : Set B1)
    (hT : ∀ ω : Ω[B1⁄ℤ], ∃ s : B1, IsUnit (φ s) ∧ s • ω ∈ Submodule.span B1 (D ℤ B1 '' T)) :
    Submodule.span B2 (D ℤ B2 '' (φ '' T)) = ⊤ := by
  let _ := φ.toAlgebra
  set M := Submodule.span B2 (D ℤ B2 '' (φ '' T)) with hM
  have hmap : ∀ ω ∈ Submodule.span B1 (D ℤ B1 '' T), KaehlerDifferential.map ℤ ℤ B1 B2 ω ∈ M := by
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨φ t, ⟨t, ht, rfl⟩, rfl⟩
    | zero => rw [map_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
    | smul c x _ hx =>
      rw [LinearMap.map_smul, ← algebraMap_smul B2 c]
      exact M.smul_mem _ hx
  have hD1 : ∀ b : B1, D ℤ B2 (φ b) ∈ M := by
    intro b
    obtain ⟨s, hs, hsb⟩ := hT (D ℤ B1 b)
    have h1 := hmap _ hsb
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul B2 s] at h1
    have h2 := M.smul_mem (hs.unit⁻¹ : B2ˣ) h1
    rw [← mul_smul] at h2
    have h3 : ((hs.unit⁻¹ : B2ˣ) : B2) * algebraMap B1 B2 s = 1 := hs.unit.inv_mul
    rw [h3, one_smul] at h2
    exact h2
  have hD : ∀ z : B2, D ℤ B2 z ∈ M := by
    intro z
    obtain ⟨a, s, hs, hz⟩ := hφ z
    have h1 : D ℤ B2 (z * φ s) = D ℤ B2 (φ a) := by rw [hz]
    rw [Derivation.leibniz] at h1
    have h2 : (φ s) • D ℤ B2 z = D ℤ B2 (φ a) - z • D ℤ B2 (φ s) := by rw [← h1]; abel
    have h3 := M.smul_mem (hs.unit⁻¹ : B2ˣ)
      (M.sub_mem (hD1 a) (M.smul_mem z (hD1 s)))
    rw [← h2, ← mul_smul] at h3
    have h4 : ((hs.unit⁻¹ : B2ˣ) : B2) * φ s = 1 := hs.unit.inv_mul
    rw [h4, one_smul] at h3
    exact h3
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  exact hD z

theorem isPBasisOfRing_map_ringEquiv (p : ℕ) {A1 A2 : Type*} [CommRing A1] [CommRing A2] (e : A1 ≃+* A2) {d : ℕ} (t : Fin d → A1)
    (ht : IsPBasisOfRing p t) : IsPBasisOfRing p (fun i => e (t i)) := by
  have hmono : ∀ α : Fin d → Fin p, NilpotentLifting.monomial (p := p) (fun i => e (t i)) α = e (NilpotentLifting.monomial (p := p) t α) := by
    intro α; simp [NilpotentLifting.monomial, map_prod, map_pow]
  intro a
  obtain ⟨c, hc, hu⟩ := ht (e.symm a)
  refine ⟨fun α => e (c α), ?_, ?_⟩
  · have := congrArg e hc
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_pow, hmono]
  · intro c' hc'
    have h1 : e.symm a = ∑ α, (e.symm (c' α)) ^ p * NilpotentLifting.monomial (p := p) t α := by
      rw [hc', map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, map_pow, hmono, RingEquiv.symm_apply_apply]
    have h2 := hu _ h1
    funext α
    have := congrFun h2 α
    rw [← this, RingEquiv.apply_symm_apply]

section
variable {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≤ maximalIdeal R)
include hI

theorem isLocalRing_quotient : IsLocalRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
  exact IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

theorem isLocalHom_quotient_mk : IsLocalHom (Ideal.Quotient.mk I) :=
  isLocalHom_of_le_jacobson_bot I (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hI)

end

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
