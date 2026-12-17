import Mathlib
import Desingularization.WeightedSupNorm.UltrafilterVanishingIdeal

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open MvPolynomial

theorem eval₂_inv_ne_zero_of_forall_eval₂_ne_zero {κ M : Type u} [Field κ] [Field M] (i : κ →+* M) (s : M)
    (hs : ∀ f : Polynomial κ, f ≠ 0 → f.eval₂ i s ≠ 0) :
    ∀ f : Polynomial κ, f ≠ 0 → f.eval₂ i s⁻¹ ≠ 0 := by
  intro f hf h0
  have hs0 : s ≠ 0 := by
    intro h
    have := hs Polynomial.X Polynomial.X_ne_zero
    rw [h, Polynomial.eval₂_X] at this
    exact this rfl
  have := hs f.reverse (by rwa [Ne, Polynomial.reverse_eq_zero])
  apply this
  letI : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs0)
  have h2 := Polynomial.eval₂_reverse_mul_pow i s⁻¹ f
  rw [h0, invOf_eq_inv, inv_inv] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ (inv_ne_zero hs0))

theorem exists_infinite_range_coeff_of_infinite_range_sum {κ L : Type u} [Field κ] [Field L] [Algebra κ L] {N : ℕ} {Γ' : Type u}
    (w : Fin N → L) (G : Γ' → Fin N → Fin N → κ) (i : Fin N)
    (hinf : (Set.range fun g => ∑ l, G g i l • w l).Infinite) :
    ∃ l0, (Set.range fun g => G g i l0).Infinite := by
  by_contra h
  push Not at h
  apply hinf
  have hfin : (Set.univ.pi fun l => Set.range fun g => G g i l).Finite :=
    Set.Finite.pi fun l => h l
  refine (hfin.image fun r : Fin N → κ => ∑ l, r l • w l).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨fun l => G g i l, fun l _ => ⟨g, rfl⟩, rfl⟩

theorem exists_ultrafilter_eventually_notMem_finset {κ : Type u} {Γ' : Type u} (τf : Γ' → κ) (hτ : (Set.range τf).Infinite) :
    ∃ U : Ultrafilter Γ', ∀ F : Finset κ, ∀ᶠ g in (U : Filter Γ'), τf g ∉ F := by
  have hne : (Filter.comap τf Filter.cofinite).NeBot := by
    refine Filter.comap_neBot fun t ht => ?_
    rw [Filter.mem_cofinite] at ht
    by_contra hcon
    push Not at hcon
    exact hτ (ht.subset fun y ⟨g, hg⟩ => hg ▸ hcon g)
  refine ⟨Ultrafilter.of (Filter.comap τf Filter.cofinite), fun F => ?_⟩
  apply Ultrafilter.of_le
  refine Filter.mem_comap.mpr ⟨(F : Set κ)ᶜ, ?_, fun g hg => hg⟩
  rw [Filter.mem_cofinite, compl_compl]
  exact F.finite_toSet

theorem exists_mul_aeval_eq_aeval_of_mem_adjoin {K L : Type u} [Field K] [Field L] [Algebra K L] {m : ℕ} (x : Fin m → L)
    (c : L) (hc : c ∈ IntermediateField.adjoin K (Set.range x)) :
    ∃ r s : MvPolynomial (Fin m) K, aeval x s ≠ 0 ∧ c * aeval x s = aeval x r := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hc
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨R, rfl⟩ := hr
  obtain ⟨S, rfl⟩ := hs
  by_cases h0 : aeval x S = 0
  · refine ⟨0, 1, by simp, ?_⟩
    simp [h0]
  · exact ⟨R, S, h0, div_mul_cancel₀ _ h0⟩

theorem exists_polynomial_relation_of_isAlgebraic_adjoin {K L : Type u} [Field K] [Field L] [Algebra K L] {m : ℕ} (x : Fin m → L) (y : L)
    (hy : IsAlgebraic (IntermediateField.adjoin K (Set.range x)) y) :
    ∃ (n : ℕ) (f : ℕ → MvPolynomial (Fin m) K), aeval x (f n) ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), aeval x (f k) * y ^ k = 0 := by
  classical
  obtain ⟨q, hq0, hq⟩ := hy
  set n := q.natDegree
  choose Rr Ss hs hrs using fun k => exists_mul_aeval_eq_aeval_of_mem_adjoin x (q.coeff k : L) (q.coeff k).2
  set P0 := ∏ k' ∈ Finset.range (n + 1), aeval x (Ss k')
  have hP0 : P0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hs k
  refine ⟨n, fun k => Rr k * ∏ k' ∈ (Finset.range (n + 1)).erase k, Ss k', ?_, ?_⟩
  · have hk : ∀ k ∈ Finset.range (n + 1),
        aeval x (Rr k * ∏ k' ∈ (Finset.range (n + 1)).erase k, Ss k') = (q.coeff k : L) * P0 := by
      intro k hk
      rw [map_mul, map_prod, ← hrs k, mul_assoc,
        Finset.mul_prod_erase (Finset.range (n + 1)) (fun k' => aeval x (Ss k')) hk]
    rw [hk n (by simp)]
    refine mul_ne_zero ?_ hP0
    have : q.coeff n ≠ 0 := by
      rw [← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq0
    exact_mod_cast this
  · have : ∑ k ∈ Finset.range (n + 1),
        aeval x (Rr k * ∏ k' ∈ (Finset.range (n + 1)).erase k, Ss k') * y ^ k =
          P0 * Polynomial.aeval y q := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_mul, map_prod, ← hrs k]
      have h1 := Finset.mul_prod_erase (Finset.range (n + 1)) (fun k' => aeval x (Ss k')) hk
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
      calc _ = (q.coeff k : L) * (aeval x (Ss k) * ∏ k' ∈ (Finset.range (n + 1)).erase k,
            aeval x (Ss k')) * y ^ k := by ring
        _ = _ := by rw [h1]; ring
    rw [this, hq, mul_zero]

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
