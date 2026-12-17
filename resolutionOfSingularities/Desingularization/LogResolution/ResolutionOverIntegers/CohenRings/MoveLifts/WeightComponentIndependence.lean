import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WeightComponent
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPolynomial

universe u

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N j : ℕ}

theorem iSupIndep_weightComponent (ι : Kb →ₐ[k] K) (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) : iSupIndep (weightComponent ι β G w) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum
  have hv' : ∀ l ∈ s, ∃ l₁ l₂ P Q, P ∈ weightedHomogeneousSubmodule G w l₁ ∧ Q ∈ weightedHomogeneousSubmodule G w l₂ ∧ evalVars ι β Q ≠ 0 ∧ l₁ - l₂ = l ∧
      v l = evalVars ι β P / evalVars ι β Q := fun l hl => mem_weightComponent.1 (hv l hl)
  choose! a b P Q hP hQ hQ0 hab hvv using hv'
  set bD := ∑ l ∈ s, b l with hbD
  let T : (Fin j → ℤ) → MvPolynomial (Fin N) Kb := fun l => P l * ∏ l' ∈ s.erase l, Q l'
  have hT : ∀ l ∈ s, T l ∈ weightedHomogeneousSubmodule G w (l + bD) := by
    intro l hl
    have h1 := mul_mem_weightedHomogeneousSubmodule (hP l hl) (prod_mem_weightedHomogeneousSubmodule (s.erase l) b Q fun l' hl' => hQ l' (Finset.mem_of_mem_erase hl'))
    refine weightedHomogeneousSubmodule_congr ?_ h1
    rw [hbD, ← Finset.add_sum_erase s b hl, eq_add_of_sub_eq (hab l hl)]
    abel
  have hΦD : ∀ l ∈ s, evalVars ι β (T l) = v l * evalVars ι β (∏ l' ∈ s, Q l') := by
    intro l hl
    rw [← Finset.mul_prod_erase s Q hl, hvv l hl]
    simp only [T, map_mul]
    field_simp [hQ0 l hl]
  have hD0 : evalVars ι β (∏ l' ∈ s, Q l') ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun l hl => hQ0 l hl
  have hsumT : ∑ l ∈ s, T l = 0 := by
    apply evalVars_injective ι β hind
    rw [map_sum, map_zero, Finset.sum_congr rfl hΦD, ← Finset.sum_mul, hsum, zero_mul]
  have hcoef : ∀ d, ∀ l ∈ s, (T l).coeff d = 0 := by
    intro d
    have hG := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero G.pc).1 G.indep
    let e : (Fin j → ℤ) → (Fin j → ℤ) := fun l => l + bD - monomialWeight w d
    have hee : ∀ l, e l - bD + monomialWeight w d = l := fun l => by simp only [e]; abel
    have he : Function.Injective e := fun l l' h => by rw [← hee l, ← hee l', h]
    have key := hG (s.image e) (fun m => (T (m - bD + monomialWeight w d)).coeff d) ?_ ?_
    · intro l hl
      have h2 := key (e l) (Finset.mem_image_of_mem e hl)
      simpa only [hee] using h2
    · intro m hm
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
      simp only [hee]
      exact hT l hl d
    · rw [Finset.sum_image (fun x _ y _ h => he h)]
      simp only [hee]
      rw [← MvPolynomial.coeff_sum, hsumT, MvPolynomial.coeff_zero_apply]
  intro l hl
  have hT0 : T l = 0 := MvPolynomial.ext _ _ fun d => by rw [hcoef d l hl, MvPolynomial.coeff_zero_apply]
  have h3 := hΦD l hl
  rw [hT0, map_zero] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_right hD0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
