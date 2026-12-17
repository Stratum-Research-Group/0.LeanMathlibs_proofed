import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.GaussLemma
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ArithmeticOfSlicePolynomials
open Polynomial

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_monic_irreducible_zmod (ℓ : ℕ) [Fact ℓ.Prime] (M : ℕ) (hM : M ≠ 0) :
    ∃ G : (ZMod ℓ)[X], G.Monic ∧ G.natDegree = M ∧ Irreducible G := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot (ZMod ℓ) (GaloisField ℓ M)
  have hint : IsIntegral (ZMod ℓ) α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly (ZMod ℓ) α, minpoly.monic hint, ?_, minpoly.irreducible hint⟩
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq (ZMod ℓ) α).1 hα, GaloisField.finrank ℓ hM]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_monic_lift_of_zmod (ℓ : ℕ) (G : (ZMod ℓ)[X]) (hG : G.Monic) :
    ∃ G' : ℤ[X], G'.map (Int.castRingHom (ZMod ℓ)) = G ∧ G'.natDegree = G.natDegree ∧ G'.Monic := by
  apply lifts_and_natDegree_eq_and_monic _ hG
  rw [lifts_iff_coeff_lifts]
  intro n
  exact ZMod.intCast_surjective (G.coeff n)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_monic_congr_mod_prime (g G : ℤ[X]) (M : ℕ) (hg : g.Monic) (hgd : g.natDegree = M) (hG : G.Monic)
    (hGd : G.natDegree = M) (ℓ : ℕ) [Fact ℓ.Prime] (P : ℤ) (hP : (P : ZMod ℓ) ≠ 0) :
    ∃ g' : ℤ[X], g'.Monic ∧ g'.natDegree = M ∧
      g'.map (Int.castRingHom (ZMod ℓ)) = G.map (Int.castRingHom (ZMod ℓ)) ∧
      ∀ ℓ' : ℕ, (ℓ' : ℤ) ∣ P → g'.map (Int.castRingHom (ZMod ℓ')) = g.map (Int.castRingHom (ZMod ℓ')) := by
  set c : ℤ := P * (((P : ZMod ℓ)⁻¹).val : ℤ) with hcdef
  have hc : (c : ZMod ℓ) = 1 := by
    rw [hcdef, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_inv_cancel₀ hP]
  have hdeg : G.degree = g.degree := by
    rw [degree_eq_natDegree hG.ne_zero, degree_eq_natDegree hg.ne_zero, hGd, hgd]
  have hlt : (G - g).degree < g.degree := by
    rw [← hdeg]
    exact degree_sub_lt_left hdeg hG.ne_zero (by rw [hG.leadingCoeff, hg.leadingCoeff])
  have hlt2 : (C c * (G - g)).degree < g.degree :=
    lt_of_le_of_lt ((degree_mul_le _ _).trans (by
      calc (C c).degree + (G - g).degree ≤ 0 + (G - g).degree := by gcongr; exact degree_C_le
        _ = (G - g).degree := zero_add _)) hlt
  refine ⟨g + C c * (G - g), hg.add_of_left hlt2, ?_, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt hlt2, hgd]
  · rw [Polynomial.map_add, Polynomial.map_mul, map_C, eq_intCast, hc, C_1, one_mul, Polynomial.map_sub,
      add_sub_cancel]
  · intro ℓ' h
    have h0 : (c : ZMod ℓ') = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd c ℓ').2 (dvd_mul_of_dvd_left h _)
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, eq_intCast, h0, C_0, zero_mul, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_monic_irreducible_mod_primes (M : ℕ) (hM : M ≠ 0) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∃ g : ℤ[X], g.Monic ∧ g.natDegree = M ∧ ∀ ℓ ∈ S, Irreducible (g.map (Int.castRingHom (ZMod ℓ))) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨X ^ M, monic_X_pow M, natDegree_X_pow M, by simp⟩
  | insert ℓ S hℓS ih =>
    obtain ⟨g, hg, hgd, hgS⟩ := ih (fun l hl => hS l (Finset.mem_insert_of_mem hl))
    have hℓ : ℓ.Prime := hS ℓ (Finset.mem_insert_self _ _)
    have := Fact.mk hℓ
    obtain ⟨G0, hG0m, hG0d, hG0i⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_monic_irreducible_zmod ℓ M hM
    obtain ⟨G, hGmap, hGd, hGm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_monic_lift_of_zmod ℓ G0 hG0m
    have hP : (((∏ l ∈ S, (l : ℤ)) : ℤ) : ZMod ℓ) ≠ 0 := by
      rw [Int.cast_prod, Finset.prod_ne_zero_iff]
      intro l hl h
      have hl' := hS l (Finset.mem_insert_of_mem hl)
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
      exact hℓS ((Nat.prime_dvd_prime_iff_eq hℓ hl').1 h ▸ hl)
    obtain ⟨g', hg'm, hg'd, hg'ℓ, hg'S⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_monic_congr_mod_prime g G M hg hgd hGm (hGd.trans hG0d) ℓ _ hP
    refine ⟨g', hg'm, hg'd, fun l hl => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · rw [hg'ℓ, hGmap]; exact hG0i
    · rw [hg'S l (Finset.dvd_prod_of_mem (fun l : ℕ => (l : ℤ)) hl)]; exact hgS l hl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_admissible_polynomial : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ExistsAdmissiblePolynomial := by
  intro p hp L N
  obtain ⟨M, hMN, hMp⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨g, hg, hgd, hgS⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.exists_monic_irreducible_mod_primes M hMp.ne_zero (insert p (L.filter Nat.Prime)) (by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hp
    · exact (Finset.mem_filter.1 hl).2)
  have hirrp := hgS p (Finset.mem_insert_self _ _)
  have := Fact.mk hp
  have hZ : Irreducible g := Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) g hg hirrp
  refine ⟨g, ⟨hg, hgd ▸ hMp, by omega, (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg.isPrimitive).1 hZ,
    hirrp⟩, fun l hl hlp => hgS l (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hl, hlp⟩))⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.ArithmeticOfSlicePolynomials
