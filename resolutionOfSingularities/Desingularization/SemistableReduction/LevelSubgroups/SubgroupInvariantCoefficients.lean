import Desingularization.SemistableReduction.LevelSubgroups.VanishingOnSubgroup
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries

noncomputable section
open MvPolynomial Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] {N : ℕ} (G : AddSubgroup (Fin N → E))

theorem pow_pow_mem_additiveElements {x : G → E} (hx : x ∈ additiveElements (E := E) p (coordFun G)) (j : ℕ) :
    x ^ p ^ j ∈ additiveElements (E := E) p (coordFun G) := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ, pow_mul]; exact pow_mem_additiveElements p (coordFun G) ih

theorem apply_add_eq_of_mem_adjoin_vanishingOnSubgroup (G₁ : AddSubgroup (Fin N → E)) {m : ℕ} (χ : Fin m → (G → E))
    (hχ : ∀ l, χ l ∈ additiveElements (E := E) p (coordFun G) ⊓ vanishingOnSubgroup G G₁) {y : G → E}
    (hy : y ∈ Algebra.adjoin E (Set.range χ)) (g e : G) (he : (e : Fin N → E) ∈ G₁) : y (g + e) = y g := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [apply_add_of_mem_additiveElements p G (mem_inf.1 (hχ l)).1, (mem_inf.1 (hχ l)).2 e he, add_zero]
  | algebraMap c => rfl
  | add a b _ _ ha hb => simp only [Pi.add_apply, ha, hb]
  | mul a b _ _ ha hb => simp only [Pi.mul_apply, ha, hb]

theorem coeff_eq_zero_of_invariant_of_linearIndependent_restrict (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) {m : ℕ} (χ : Fin m → (G → E))
    (hχ : ∀ l, χ l ∈ additiveElements (E := E) p (coordFun G) ⊓ vanishingOnSubgroup G G₁) {r : ℕ} (β : Fin r → (G → E))
    (hβA : ∀ j, β j ∈ additiveElements (E := E) p (coordFun G))
    (hβli : LinearIndependent E (fun j => restrictToSubgroup G G₁ h1G (β j)))
    (x : (Fin r → Fin p) → (G → E)) (hx : ∀ k, x k ∈ Algebra.adjoin E (Set.range χ)) (Ft : G → E)
    (hFt : Ft = ∑ k, x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k)
    (hinv : ∀ g e : G, (e : Fin N → E) ∈ G₁ → Ft (g + e) = Ft g) : ∀ k, k ≠ 0 → x k = 0 := by
  classical
  intro k hk
  funext g
  let βh : Fin r → (G₁ →+ E) := fun j => addMonoidHomOfMemAdditiveElements p G (hβA j) G₁ h1G
  have hβh : (fun j => ⇑(βh j)) = fun j => restrictToSubgroup G G₁ h1G (β j) := rfl
  have hpbw := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.linearIndependent_truncMonomial_addMonoidHom p βh (by rw [hβh]; exact hβli)
  let a : (Fin r → Fin p) → E := fun k => x k g
  let b : Fin r → E := fun j => β j g
  have hQ : aeval (fun j => ⇑(βh j)) (shiftedTruncatedPolynomial p b a - C (Ft g)) = 0 := by
    funext e
    rw [aeval_pi_apply]
    have h2 : ∀ k', x k' (g + ⟨e.1, h1G e.2⟩) = x k' g := fun k' => apply_add_eq_of_mem_adjoin_vanishingOnSubgroup p G G₁ χ hχ (hx k') g _ e.2
    have h3 : ∀ j, β j (g + ⟨e.1, h1G e.2⟩) = β j g + βh j e := fun j => apply_add_of_mem_additiveElements p G (hβA j) g _
    have h1 : ∑ k', x k' g * ∏ j, (β j g + βh j e) ^ (k' j : ℕ) = Ft g := by
      rw [← hinv g ⟨e.1, h1G e.2⟩ e.2, hFt]
      simp only [Finset.sum_apply, Pi.mul_apply]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [h2 k']
      congr 1
      simp only [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, Finset.prod_apply, Pi.pow_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [h3 j]
    simp only [shiftedTruncatedPolynomial, map_sub, eval_sum, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X, Pi.zero_apply]
    rw [← h1]
    simp only [a, b, sub_self]
  have hQ0 := eq_zero_of_degreeOf_lt_of_aeval_eq_zero p _ hpbw _ (lt_of_mem_support_shiftedTruncatedPolynomial_sub_C p b a (Ft g)) hQ
  exact coeff_eq_zero_of_shiftedTruncatedPolynomial_eq_C p b a (Ft g) (sub_eq_zero.1 hQ0) k hk

end
end
end Desingularization.SemistableReduction.AnalyticFrames.AdditiveSeries
