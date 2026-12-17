import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.IntegralSpan
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.GaussSubring
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.ValuationOfLinearRelation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

open Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation in
theorem gaussRing_integralClosure_finite_of_essFiniteType : GaussRingIntegralClosureFiniteOfEssFiniteType.{u} := by
  intro C _ vC hg hVT K _ _ n t ht hK
  have iC : IsAlgClosed C := hg.1
  have iL : IsLocalRing (gaussSubring vC t) := gaussSubring_isLocalRing vC ht.1
  obtain ⟨N, hN⟩ := gaussSubring_hasUnitLinearRelation vC ht hK
  have key := exists_finset_isIntegral_iff_mem_span (O := gaussSubring vC t) hN ?_
  · exact key
  intro V hV
  have hle1 : ∀ c : C, V.valuation (algebraMap C K c) ≤ 1 ↔ vC c ≤ 1 := by
    intro c
    constructor
    · intro h
      by_contra hcon
      have hlt : 1 < vC c := not_le.mp hcon
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp at hlt
      have h1 : vC c⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
      have h2 : V.valuation (algebraMap C K c⁻¹) < 1 := by
        apply hV.2 _ (algebraMap_mem_gaussRing_of_valuation_le_one vC _ h1.le)
        intro h3
        rw [map_inv₀, inv_inv] at h3
        exact hcon (valuation_le_one_of_algebraMap_mem_gaussRing vC ht.1 c h3)
      have h4 := mul_lt_one_of_lt_of_le h2 h
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one] at h4
      exact lt_irrefl _ h4
    · intro h
      exact valuation_le_one_of_mem hV (algebraMap_mem_gaussRing_of_valuation_le_one vC c h)
  have hequiv : (V.valuation.comap (algebraMap C K)).IsEquiv vC := Valuation.isEquiv_of_val_le_one hle1
  have h1 : ∀ c c' : C, V.valuation (algebraMap C K c) ≤ V.valuation (algebraMap C K c') ↔ vC c ≤ vC c' :=
    fun c c' => hequiv c c'
  have h2 : ∀ x, ∃ c : C, V.valuation x = V.valuation (algebraMap C K c) :=
    exists_valuation_eq_valuation_algebraMap_of_linear_relation V.valuation hN (fun y hy => by
      obtain ⟨c, u, hu, rfl⟩ := exists_eq_algebraMap_mul_isUnitIn_of_mem_gaussRing vC ht.1 y hy
      exact ⟨c, by rw [map_mul, valuation_eq_one_of_isUnitIn hV hu, mul_one]⟩)
  obtain ⟨w, hwC, hwν⟩ := exists_nnreal_valuation_extending_of_forall_eq_const vC V.valuation h1 h2
  have hw1 : ∀ x, w x ≤ 1 ↔ V.valuation x ≤ 1 := fun x => by
    have h0 := hwν x 1
    rwa [map_one, map_one] at h0
  have hw1' : ∀ x, w x = 1 ↔ V.valuation x = 1 := fun x => by
    have h0 := hwν 1 x
    rw [map_one, map_one] at h0
    rw [le_antisymm_iff, le_antisymm_iff, hw1, h0]
  have hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w t := by
    intro P hP1 hP2
    rw [hw1']
    obtain ⟨P', rfl⟩ := exists_map_eq_of_valuation_coeff_le_one vC P hP1
    obtain ⟨d, hd⟩ := hP2
    rw [MvPolynomial.coeff_map] at hd
    rw [aeval_map_algebraMap_integer]
    exact valuation_eq_one_of_isUnitIn hV (isUnitIn_aeval_of_isPrimitive vC ht.1 P' ((isPrimitive_iff_exists_valuation_coeff_eq_one vC P').mpr ⟨d, hd⟩))
  obtain ⟨E, ⟨G, hG⟩, hE1, hE2⟩ := hVT K n t w ht hK hwC hres
  have hEcl : ∀ e ∈ E, e ∈ Subring.closure ((gaussSubring vC t : Set K) ∪ ↑G) := by
    intro e he
    rw [← hG] at he
    have h0 : e ∈ (Algebra.adjoin vC.integer (G : Set K)).toSubring := he
    rw [Algebra.adjoin_eq_ring_closure] at h0
    refine Subring.closure_mono ?_ h0
    apply Set.union_subset_union_left
    rintro _ ⟨r, rfl⟩
    exact (gaussRing vC t).algebraMap_mem r
  refine ⟨G, fun g hg => ?_, fun x hx => ?_⟩
  · rw [← V.valuation_le_one_iff, ← hw1]
    exact hE1 g (hG ▸ Algebra.subset_adjoin hg)
  · obtain ⟨a, ha, b, hb, hwb, hx'⟩ := hE2 x ((hw1 x).mpr ((V.valuation_le_one_iff x).mpr hx))
    exact ⟨a, hEcl a ha, b, hEcl b hb, (hw1' b).mp hwb, hx'⟩

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
