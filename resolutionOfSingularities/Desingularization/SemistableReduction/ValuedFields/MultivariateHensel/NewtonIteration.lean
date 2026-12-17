import Desingularization.SemistableReduction.ValuedFields.MultivariateHensel.HenselSystem
open MvPolynomial
namespace Desingularization.SemistableReduction.RegularModels.HenselSystems.MultivariateHensel

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] {m : ℕ}

theorem aeval_add_eq_taylor_expansion (J : Ideal C) (y δ : Fin m → C) (hδ : ∀ i, δ i ∈ J) (G : MvPolynomial (Fin m) A) :
    ∃ n : Fin m → C, (∀ j, n j ∈ J) ∧
      aeval (y + δ) G = aeval y G + ∑ j, (aeval y (pderiv j G) + n j) * δ j := by
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => J.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨n, hn, e⟩ := hp
    obtain ⟨n', hn', e'⟩ := hq
    refine ⟨n + n', fun j => J.add_mem (hn j) (hn' j), ?_⟩
    rw [map_add, map_add, e, e', add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, Pi.add_apply]; ring
  | mul_X p k hp =>
    obtain ⟨n, hn, e⟩ := hp
    refine ⟨fun j => n j * y k + (aeval y (pderiv j p) + n j) * δ k,
      fun j => J.add_mem (J.mul_mem_right _ (hn j)) (J.mul_mem_left _ (hδ k)), ?_⟩
    have h1 : ∀ j, (aeval y (pderiv j (p * X k)) + (n j * y k + (aeval y (pderiv j p) + n j) * δ k)) * δ j
        = (aeval y (pderiv j p) + n j) * δ j * (y k + δ k) + (if k = j then aeval y p * δ j else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X]
      by_cases h : k = j
      · subst h; simp; ring
      · simp [h]; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_mul]
    rw [map_mul, map_mul, e, aeval_X, aeval_X, Pi.add_apply]; ring

theorem aeval_add_sub_taylor_linear_mem_sq (J : Ideal C) (y δ : Fin m → C) (hδ : ∀ i, δ i ∈ J) (G : MvPolynomial (Fin m) A) :
    aeval (y + δ) G - aeval y G - ∑ j, aeval y (pderiv j G) * δ j ∈ J * J := by
  obtain ⟨n, hn, e⟩ := aeval_add_eq_taylor_expansion J y δ hδ G
  have : aeval (y + δ) G - aeval y G - ∑ j, aeval y (pderiv j G) * δ j = ∑ j, n j * δ j := by
    rw [e]; simp only [add_mul, Finset.sum_add_distrib]; ring
  rw [this]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hn j) (hδ j)

theorem aeval_sub_aeval_mem_of_sub_mem (J : Ideal C) (y y' : Fin m → C) (h : ∀ i, y' i - y i ∈ J)
    (G : MvPolynomial (Fin m) A) : aeval y' G - aeval y G ∈ J := by
  obtain ⟨n, -, e⟩ := aeval_add_eq_taylor_expansion J y (y' - y) h G
  rw [add_sub_cancel] at e
  rw [e, add_sub_cancel_left]
  exact Ideal.sum_mem _ fun j _ => J.mul_mem_left _ (h j)

theorem det_sub_det_mem_of_sub_mem (J : Ideal C) (M M' : Matrix (Fin m) (Fin m) C) (h : ∀ i j, M' i j - M i j ∈ J) :
    M'.det - M.det ∈ J := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact Ideal.Quotient.eq.2 (h i j)

theorem det_jacobian_sub_det_jacobian_mem (J : Ideal C) (G : Fin m → MvPolynomial (Fin m) A) (y y' : Fin m → C)
    (h : ∀ i, y' i - y i ∈ J) : (jacobian G y').det - (jacobian G y).det ∈ J :=
  det_sub_det_mem_of_sub_mem J _ _ fun _ _ => aeval_sub_aeval_mem_of_sub_mem J y y' h _

end Desingularization.SemistableReduction.RegularModels.HenselSystems.MultivariateHensel
