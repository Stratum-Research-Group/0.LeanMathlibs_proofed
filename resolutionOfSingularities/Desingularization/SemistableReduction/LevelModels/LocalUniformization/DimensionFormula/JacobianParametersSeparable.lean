import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RelationVariables
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
open MvPolynomial

variable {k σ : Type*} [Field k] [DecidableEq σ] [Fintype σ]

theorem exists_jacobianParameters_of_isSeparable (q : Ideal (MvPolynomial σ k)) [q.IsPrime] {c d : ℕ} (h : σ ≃ Fin c ⊕ Fin d)
    {L : Type*} [Field L] [Algebra k L] (φ : MvPolynomial σ k →ₐ[k] L) (hφ : ∀ x, φ x = 0 ↔ x ∈ q)
    (hb : AlgebraicIndependent k (fun j => φ (X (h.symm (Sum.inr j)))))
    (hsep : ∀ x : L, IsSeparable (IntermediateField.adjoin k
      (Set.range (fun j => φ (X (h.symm (Sum.inr j)))))) x)
    (hht : q.height = c) :
    ∃ (y'' : Fin c → MvPolynomial σ k) (W'' : Fin d → MvPolynomial σ k),
    (∀ j, y'' j ∈ q) ∧ (∀ f ∈ q, ∃ t ∉ q, t * f ∈ Ideal.span (Set.range y'')) ∧
    (∀ P : MvPolynomial (Fin d) k, P ≠ 0 → MvPolynomial.aeval W'' P ∉ q) ∧
    (∀ G : MvPolynomial σ k, ∃ P : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o G W'') P ∈ q ∧
      MvPolynomial.aeval (fun o => Option.elim o G W'') (MvPolynomial.pderiv none P) ∉ q) ∧
    Matrix.det (Matrix.of fun (i l : Fin c ⊕ Fin d) =>
      MvPolynomial.pderiv (h.symm l) (Sum.elim y'' W'' i)) ∉ q := by
  let W'' : Fin d → MvPolynomial σ k := fun j => X (h.symm (Sum.inr j))
  let b : Fin d → L := fun j => φ (X (h.symm (Sum.inr j)))
  choose P hP0 hP1 using fun i : Fin c => exists_mvPolynomial_pderiv_ne_zero_of_isSeparable b (φ (X (h.symm (Sum.inl i)))) (hsep _)
  let y'' : Fin c → MvPolynomial σ k := fun i => rename (relationVariables h i) (P i)
  have hyq : ∀ i, y'' i ∈ q := fun i => (hφ _).1 (by
    simp only [y'']; rw [rename_relationVariables_eq_aeval, map_aeval_option_elim]; exact hP0 i)
  have hdy : ∀ i, pderiv (h.symm (Sum.inl i)) (y'' i) ∉ q := by
    intro i hq
    have := (hφ _).2 hq
    simp only [y''] at this
    rw [pderiv_rename_relationVariables_self, rename_relationVariables_eq_aeval, map_aeval_option_elim] at this
    exact hP1 i this
  have hind : ∀ (a : Fin c → MvPolynomial σ k) (u : MvPolynomial σ k), u ∉ q →
      u * ∑ i, a i * y'' i ∈ q ^ 2 → ∀ i, a i ∈ q := by
    intro a u hu hsq i
    have h1 := pderiv_mem_of_mem_sq q (h.symm (Sum.inl i)) hsq
    have hS : ∑ l, a l * y'' l ∈ q := Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hyq l)
    rw [pderiv_mul] at h1
    have h2 := (Ideal.add_mem_iff_right q (Ideal.mul_mem_left _ _ hS)).1 h1
    have h3 : pderiv (h.symm (Sum.inl i)) (∑ l, a l * y'' l) =
        (∑ l, pderiv (h.symm (Sum.inl i)) (a l) * y'' l) + a i * pderiv (h.symm (Sum.inl i)) (y'' i) := by
      rw [map_sum]
      simp_rw [pderiv_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · intro l _ hl; simp only [y'']; rw [pderiv_rename_relationVariables_of_ne h (Ne.symm hl), mul_zero]
      · simp
    rw [h3, mul_add] at h2
    have h4 := (Ideal.add_mem_iff_right q (Ideal.mul_mem_left _ _
      (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hyq l)))).1 h2
    rcases Ideal.IsPrime.mem_or_mem ‹_› h4 with h5 | h5
    · exact absurd h5 hu
    rcases Ideal.IsPrime.mem_or_mem ‹_› h5 with h6 | h6
    · exact h6
    · exact absurd h6 (hdy i)
  refine ⟨y'', W'', hyq, exists_mul_mem_span_of_height_eq q y'' hyq hht hind, ?_, ?_, ?_⟩
  · intro Q hQ hq
    have := (hφ _).2 hq
    rw [← AlgHom.comp_apply, comp_aeval] at this
    exact hQ ((algebraicIndependent_iff.1 hb) Q this)
  · intro G
    obtain ⟨Q, hQ0, hQ1⟩ := exists_mvPolynomial_pderiv_ne_zero_of_isSeparable b (φ G) (hsep _)
    refine ⟨Q, (hφ _).1 (by rw [map_aeval_option_elim]; exact hQ0), fun hq => hQ1 ?_⟩
    have := (hφ _).2 hq
    rw [map_aeval_option_elim] at this
    exact this
  · let M := Matrix.of fun (i l : Fin c ⊕ Fin d) => pderiv (h.symm l) (Sum.elim y'' W'' i)
    have hM : M = Matrix.fromBlocks (Matrix.diagonal fun i => pderiv (h.symm (Sum.inl i)) (y'' i))
        M.toBlocks₁₂ 0 1 := by
      refine Matrix.ext fun i l => ?_
      rcases i with i | j <;> rcases l with l | l'
      · simp only [M, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Sum.elim_inl, Matrix.diagonal_apply]
        split_ifs with e
        · subst e; rfl
        · exact pderiv_rename_relationVariables_of_ne h (Ne.symm e) _
      · rfl
      · simp only [M, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Sum.elim_inr, Matrix.zero_apply, W'']
        apply pderiv_X_of_ne
        simp
      · simp only [M, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, Matrix.one_apply, W'']
        split_ifs with e
        · subst e; exact pderiv_X_self _
        · apply pderiv_X_of_ne
          simpa using e
    have hdet : M.det = ∏ i, pderiv (h.symm (Sum.inl i)) (y'' i) := by
      rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_diagonal]
    change M.det ∉ q
    rw [hdet]; intro hq
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff).1 hq
    exact hdy i hi

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
