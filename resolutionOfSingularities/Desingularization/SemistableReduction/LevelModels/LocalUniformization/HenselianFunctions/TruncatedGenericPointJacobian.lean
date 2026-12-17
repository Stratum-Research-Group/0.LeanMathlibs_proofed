import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TruncatedGenericPoint
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace TateHensel

variable {e m : ℕ}

theorem eval₂_eq_add_mul_pderiv_of_mul_self_eq_zero {R K ι : Type*} [CommRing R] [CommRing K] [DecidableEq ι] (φ : R →+* K) (y y' : ι → K)
    (j : ι) (t : K) (ht : t * t = 0) (hy : ∀ i, y' i = y i + if i = j then t else 0) (Q : MvPolynomial ι R) :
    eval₂ φ y' Q = eval₂ φ y Q + t * eval₂ φ y (pderiv j Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]; ring
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X, hp, hy i, pderiv_mul, pderiv_X, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, mul_one, if_pos rfl]
      linear_combination (eval₂ φ y (pderiv i p)) * ht
    · rw [Pi.single_eq_of_ne h, mul_zero, eval₂_zero, if_neg h]
      ring

variable {A : Type u} [CommRing A]

theorem eval₂_inlHom_inl_eq_inl_aeval {ι : Type*} (x : ι → A) (P : MvPolynomial ι A) :
    eval₂ (TrivSqZeroExt.inlHom A A) (fun k => TrivSqZeroExt.inl (x k)) P =
      TrivSqZeroExt.inl (aeval x P) := by
  rw [aeval_def]
  have := eval₂_comp_left (TrivSqZeroExt.inlHom A A) (algebraMap A A) x P
  rw [Algebra.algebraMap_self, RingHom.comp_id] at this
  exact this.symm

theorem aeval_pderiv_coeff_substTruncatedGenericPoint (N : Finset (Fin e →₀ ℕ)) (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (d1 : Fin e →₀ ℕ) (hd1 : d1 ∈ N) (l : Fin m) (d2 : N) :
    aeval (fun k : Fin m × N => coeff (k.2 : Fin e →₀ ℕ) (y₀ k.1)) (pderiv (l, d2) (coeff d1 (substTruncatedGenericPoint N Q))) =
      if (d2 : Fin e →₀ ℕ) ≤ d1 then coeff (d1 - (d2 : Fin e →₀ ℕ)) (aeval y₀ (pderiv l Q)) else 0 := by
  classical
  set x₀ : Fin m × N → A := fun k => coeff (k.2 : Fin e →₀ ℕ) (y₀ k.1) with hx₀
  let ι := TrivSqZeroExt.inlHom A A
  let ε : DualNumber A := DualNumber.eps
  let x' : Fin m × N → DualNumber A := fun k => TrivSqZeroExt.inl (x₀ k) + if k = (l, d2) then ε else 0
  have h1 := eval₂_eq_add_mul_pderiv_of_mul_self_eq_zero ι (fun k => TrivSqZeroExt.inl (x₀ k)) x' (l, d2) ε DualNumber.eps_mul_eps
    (fun k => rfl) (coeff d1 (substTruncatedGenericPoint N Q))
  rw [eval₂_inlHom_inl_eq_inl_aeval, eval₂_inlHom_inl_eq_inl_aeval, eval₂_coeff_substTruncatedGenericPoint] at h1
  have h2 : ∀ l', truncatedPolynomial N x' l' = truncatedPolynomial N (fun k => TrivSqZeroExt.inl (x₀ k)) l' +
      if l' = l then monomial (d2 : Fin e →₀ ℕ) ε else 0 := by
    intro l'
    have hs : ∀ d3 : N, monomial (d3 : Fin e →₀ ℕ) (if ((l', d3) : Fin m × N) = (l, d2) then ε else 0) =
        if l' = l ∧ d3 = d2 then monomial (d2 : Fin e →₀ ℕ) ε else 0 := by
      intro d3
      by_cases h : l' = l ∧ d3 = d2
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [if_neg h, if_neg (by simpa [Prod.ext_iff] using h), map_zero]
    simp only [truncatedPolynomial, x', map_add, Finset.sum_add_distrib, hs]
    congr 1
    by_cases hl : l' = l
    · simp [hl]
    · simp [hl]
  have h3 : (fun l' => truncatedPolynomial N (fun k => TrivSqZeroExt.inl (x₀ k)) l') = fun l' => map ι (truncatedPolynomial N x₀ l') := by
    funext l'
    simp [truncatedPolynomial, map_sum, map_monomial, ι]
  have hsq : monomial (d2 : Fin e →₀ ℕ) ε * monomial (d2 : Fin e →₀ ℕ) ε = 0 := by
    rw [monomial_mul, DualNumber.eps_mul_eps, monomial_zero]
  have h4 := eval₂_eq_add_mul_pderiv_of_mul_self_eq_zero (map ι) (fun l' => truncatedPolynomial N (fun k => TrivSqZeroExt.inl (x₀ k)) l') (truncatedPolynomial N x') l
    (monomial (d2 : Fin e →₀ ℕ) ε) hsq h2 Q
  have h5 : ∀ P : MvPolynomial (Fin m) (MvPolynomial (Fin e) A),
      eval₂ (map ι) (fun l' => map ι (truncatedPolynomial N x₀ l')) P = map ι (aeval (truncatedPolynomial N x₀) P) := by
    intro P
    rw [aeval_def]
    have := eval₂_comp_left (map ι) (algebraMap (MvPolynomial (Fin e) A) (MvPolynomial (Fin e) A)) (truncatedPolynomial N x₀) P
    rw [Algebra.algebraMap_self, RingHom.comp_id] at this
    exact this.symm
  rw [h3, h5, h5] at h4
  rw [h4, MvPolynomial.coeff_add_apply, coeff_map, coeff_monomial_mul', coeff_map] at h1
  have h6 := congrArg TrivSqZeroExt.snd h1
  have htr : ∀ a ∈ N, coeff a (aeval (truncatedPolynomial N x₀) (pderiv l Q)) = coeff a (aeval y₀ (pderiv l Q)) := by
    intro a ha
    rw [aeval_def, aeval_def]
    exact coeff_eval₂_congr_of_isLowerSet N hN _ _ _ (fun l' b hb => by rw [coeff_truncatedPolynomial N _ l' b hb]) _ a ha
  by_cases hd : (d2 : Fin e →₀ ℕ) ≤ d1
  · rw [if_pos hd] at h6 ⊢
    rw [← htr _ (hN _ hd1 _ tsub_le_self)]
    simpa [ι, ε, DualNumber.snd_mul] using h6.symm
  · rw [if_neg hd] at h6 ⊢
    simpa [ι, ε, DualNumber.snd_mul] using h6.symm

theorem det_jacobian_substTruncatedGenericPoint_sub_one_mem (I : Ideal A) (N : Finset (Fin e →₀ ℕ)) (hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N)
    (G' : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (hjac : ∀ i l, aeval y₀ (pderiv l (G' i)) - (if i = l then 1 else 0) ∈ I.map C) :
    (Matrix.of fun (k k' : Fin m × N) => aeval (fun k : Fin m × N => coeff (k.2 : Fin e →₀ ℕ) (y₀ k.1))
      (pderiv k' (coeff (k.2 : Fin e →₀ ℕ) (substTruncatedGenericPoint N (G' k.1))))).det - 1 ∈ I := by
  classical
  rw [← Ideal.Quotient.eq, RingHom.map_det, map_one]
  convert Matrix.det_one (n := Fin m × N) (R := A ⧸ I)
  ext ⟨i, d1⟩ ⟨l, d2⟩
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  rw [aeval_pderiv_coeff_substTruncatedGenericPoint N hN y₀ (G' i) d1 d1.2 l d2]
  have hc := (mem_map_C_iff.1 (hjac i l)) ((d1 : Fin e →₀ ℕ) - d2)
  rw [AddMonoidAlgebra.coeff_sub_apply] at hc
  by_cases hd : (d2 : Fin e →₀ ℕ) ≤ d1
  · rw [if_pos hd, Ideal.Quotient.eq.2 hc]
    by_cases hil : i = l
    · subst hil
      by_cases hdd : d1 = d2
      · subst hdd; simp [coeff_one]
      · have : ((d1 : Fin e →₀ ℕ) - d2) ≠ 0 := by
          intro h0
          exact hdd (Subtype.ext (le_antisymm (tsub_eq_zero_iff_le.1 h0) hd))
        simp [coeff_one, Ne.symm this, hdd]
    · simp [hil]
  · rw [if_neg hd, map_zero]
    have : ¬ ((i, d1) : Fin m × N) = (l, d2) := by
      intro h
      simp only [Prod.mk.injEq] at h
      exact hd (by rw [h.2])
    rw [if_neg this]

end TateHensel
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
