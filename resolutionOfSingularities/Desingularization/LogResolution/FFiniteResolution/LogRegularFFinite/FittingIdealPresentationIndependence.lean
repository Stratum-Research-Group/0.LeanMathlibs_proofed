import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.JacobianCriterion
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCubeLocalization
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.FittingIdealLocalization
open MvPolynomial Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianCriterion Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e : ℕ} (δ : Fin e → Derivation ℤ k k)
variable {σ : Type} (θ : σ → K) (y : K) (P H : MvPolynomial σ k)

noncomputable def appendVariable : Option σ → K := fun o => Option.elim o y θ

theorem aeval_appendVariable_rename_some (g : MvPolynomial σ k) : aeval (appendVariable θ y) (rename some g) = aeval θ g := by
  rw [aeval_rename]; rfl

theorem jacobianRow_appendVariable_rename_some (g : MvPolynomial σ k) :
    jacobianRow δ (appendVariable θ y) (rename some g) = extendRowByZero (jacobianRow δ θ g) := by
  funext c
  cases c with
  | inl o =>
    cases o with
    | none =>
      show aeval _ (pderiv none (rename some g)) = 0
      rw [pderiv_eq_zero_of_notMem_vars (none_notMem_vars_rename_some g), map_zero]
    | some i =>
      show aeval _ (pderiv (some i) (rename some g)) = aeval θ (pderiv i g)
      rw [pderiv_rename (Option.some_injective _), aeval_appendVariable_rename_some]
  | inr m =>
    show aeval _ (coeffDeriv (δ m) (rename some g)) = aeval θ (coeffDeriv (δ m) g)
    rw [coeffDeriv_rename, aeval_appendVariable_rename_some]

noncomputable def fractionRelation : MvPolynomial (Option σ) k := rename some H * X none - rename some P

theorem aeval_appendVariable_fractionRelation (hy : aeval θ H * y = aeval θ P) : aeval (appendVariable θ y) (fractionRelation P H) = 0 := by
  unfold fractionRelation
  rw [map_sub, map_mul, aeval_X, aeval_appendVariable_rename_some, aeval_appendVariable_rename_some]
  show aeval θ H * y - aeval θ P = 0
  rw [hy, sub_self]

theorem jacobianRow_fractionRelation_none : jacobianRow δ (appendVariable θ y) (fractionRelation P H) (Sum.inl none) = aeval θ H := by
  show aeval _ (pderiv none (rename some H * X none - rename some P)) = aeval θ H
  rw [map_sub, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (none_notMem_vars_rename_some H),
    pderiv_eq_zero_of_notMem_vars (none_notMem_vars_rename_some P), smul_eq_mul, mul_one, smul_zero, add_zero, sub_zero]
  exact aeval_appendVariable_rename_some θ y H

theorem exists_pow_mul_eq_rename_add_mul_fractionRelation (g : MvPolynomial (Option σ) k) :
    ∃ (N : ℕ) (gt : MvPolynomial σ k) (c : MvPolynomial (Option σ) k),
      rename some H ^ N * g = rename some gt + c * fractionRelation P H := by
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨N1, g1, c1, h1⟩ := hf
    obtain ⟨N2, g2, c2, h2⟩ := hg
    refine ⟨N1 + N2, H ^ N2 * g1 + H ^ N1 * g2, rename some H ^ N2 * c1 + rename some H ^ N1 * c2, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    linear_combination (rename some H ^ N2) * h1 + (rename some H ^ N1) * h2
  | mul_X f o hf =>
    obtain ⟨N, g1, c1, h1⟩ := hf
    cases o with
    | none =>
      refine ⟨N + 1, P * g1, rename some g1 + rename some H * X none * c1, ?_⟩
      rw [map_mul]
      unfold fractionRelation at h1 ⊢
      linear_combination (rename some H * X none) * h1
    | some i =>
      refine ⟨N, g1 * X i, c1 * X (some i), ?_⟩
      rw [map_mul, rename_X]
      linear_combination (X (some i)) * h1

theorem appendVariable_mem (R : Subalgebra k K) (hθ : ∀ i, θ i ∈ R) (hyR : y ∈ R) : ∀ o, appendVariable θ y o ∈ R := by
  intro o; cases o with
  | none => exact hyR
  | some i => exact hθ i

theorem jacobianRow_appendVariable_mem_span (R : Subalgebra k K) (hθ : ∀ i, θ i ∈ R) (hyR : y ∈ R)
    (hy : aeval θ H * y = aeval θ P) (hH : aeval θ H ≠ 0) (hHi : (aeval θ H)⁻¹ ∈ R)
    (g : MvPolynomial (Option σ) k) (hg : aeval (appendVariable θ y) g = 0) :
    jacobianRow δ (appendVariable θ y) g ∈ Submodule.span R (extendRowByZero '' relationRows δ θ ∪ {jacobianRow δ (appendVariable θ y) (fractionRelation P H)}) := by
  obtain ⟨N, gt, c, hgc⟩ := exists_pow_mul_eq_rename_add_mul_fractionRelation P H g
  have hu0 := aeval_appendVariable_fractionRelation θ y P H hy
  have hthy := appendVariable_mem θ y R hθ hyR
  have hgt : aeval θ gt = 0 := by
    have h2 := congrArg (aeval (appendVariable θ y)) hgc
    rw [map_mul, hg, mul_zero, map_add, map_mul, hu0, mul_zero, add_zero, aeval_appendVariable_rename_some] at h2
    exact h2.symm
  have hrow := congrArg (jacobianRow δ (appendVariable θ y)) hgc
  rw [jacobianRow_mul_of_aeval_eq_zero δ _ _ _ hg, jacobianRow_add, jacobianRow_mul_of_aeval_eq_zero δ _ _ _ hu0, jacobianRow_appendVariable_rename_some] at hrow
  have hmem : (fun c' => aeval (appendVariable θ y) (rename some H ^ N) * jacobianRow δ (appendVariable θ y) g c') ∈
      Submodule.span R (extendRowByZero '' relationRows δ θ ∪ {jacobianRow δ (appendVariable θ y) (fractionRelation P H)}) := by
    rw [hrow]
    exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨jacobianRow δ θ gt, ⟨gt, hgt, rfl⟩, rfl⟩))
      (fun_mul_mem_span R (aeval_mem_of_forall_mem R hthy c) (Submodule.subset_span (Or.inr rfl)))
  have hinv := fun_mul_mem_span R (R.pow_mem hHi N) hmem
  convert hinv using 1
  funext c'
  rw [map_pow, aeval_appendVariable_rename_some, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hH, one_pow, one_mul]

theorem minors_extendRowByZero_subset_span_minors (R : Subalgebra k K) (hθ : ∀ i, θ i ∈ R) (hyR : y ∈ R) (n : ℕ) :
    minors (extendRowByZero '' relationRows δ θ ∪ {jacobianRow δ (appendVariable θ y) (fractionRelation P H)}) (n+1) ⊆ Submodule.span R (minors (relationRows δ θ) n) := by
  classical
  rintro x ⟨w, C, hw, rfl⟩
  have hent : ∀ r c, w r c ∈ R := by
    intro r c
    rcases hw r with ⟨v, ⟨g, -, rfl⟩, hv⟩ | h
    · rw [← hv]
      cases c with
      | inl o =>
        cases o with
        | none => exact R.zero_mem
        | some i => exact jacobianRow_mem δ R hθ g (Sum.inl i)
      | inr m => exact jacobianRow_mem δ R hθ g (Sum.inr m)
    · rw [Set.mem_singleton_iff.1 h]
      exact jacobianRow_mem δ R (appendVariable_mem θ y R hθ hyR) _ _
  by_cases h1 : ∀ r, w r ∈ extendRowByZero '' relationRows δ θ
  · exact det_mem_span_of_minors_mem_span R w C 0 (hent 0) (fun j => det_extendRowByZero_mem_span_minors δ θ R _ _ (fun a => h1 _))
  · push_neg at h1
    obtain ⟨r, hr⟩ := h1
    have hr0 := Set.mem_singleton_iff.1 ((hw r).resolve_left hr)
    by_cases h2 : ∀ j, w (r.succAbove j) ∈ extendRowByZero '' relationRows δ θ
    · exact det_mem_span_of_minors_mem_span R w C r (hent r) (fun j => det_extendRowByZero_mem_span_minors δ θ R _ _ h2)
    · push_neg at h2
      obtain ⟨j, hj⟩ := h2
      have hj0 := Set.mem_singleton_iff.1 ((hw _).resolve_left hj)
      rw [Matrix.det_zero_of_row_eq (Fin.succAbove_ne r j).symm (by
        funext c
        show w r (C c) = w (r.succAbove j) (C c)
        rw [hr0, hj0])]
      exact Submodule.zero_mem _

theorem minors_subset_span_minors_appendVariable (R : Subalgebra k K) (hy : aeval θ H * y = aeval θ P) (hH : aeval θ H ≠ 0)
    (hHi : (aeval θ H)⁻¹ ∈ R) (n : ℕ) :
    minors (relationRows δ θ) n ⊆ Submodule.span R (minors (relationRows δ (appendVariable θ y)) (n+1)) := by
  classical
  rintro x ⟨v, C, hv, rfl⟩
  choose g hg hgv using hv
  have hdet : (Matrix.of fun a b =>
      (Matrix.vecCons (jacobianRow δ (appendVariable θ y) (fractionRelation P H)) (fun r => extendRowByZero (v r)) : Fin (n+1) → Option σ ⊕ Fin e → K) a
        ((Matrix.vecCons (Sum.inl none) (fun j => sumMapSome (C j)) : Fin (n+1) → Option σ ⊕ Fin e) b)).det ∈
      minors (relationRows δ (appendVariable θ y)) (n+1) := by
    refine ⟨_, _, fun r => ?_, rfl⟩
    refine Fin.cases ?_ (fun r => ?_) r
    · rw [Matrix.cons_val_zero]; exact ⟨_, aeval_appendVariable_fractionRelation θ y P H hy, rfl⟩
    · rw [Matrix.cons_val_succ]
      refine ⟨rename some (g r), ?_, ?_⟩
      · show aeval _ (rename some (g r)) = 0
        rw [aeval_appendVariable_rename_some]; exact hg r
      · rw [jacobianRow_appendVariable_rename_some, hgv r]
  have heq : (Matrix.of fun a b =>
      (Matrix.vecCons (jacobianRow δ (appendVariable θ y) (fractionRelation P H)) (fun r => extendRowByZero (v r)) : Fin (n+1) → Option σ ⊕ Fin e → K) a
        ((Matrix.vecCons (Sum.inl none) (fun j => sumMapSome (C j)) : Fin (n+1) → Option σ ⊕ Fin e) b)).det =
      aeval θ H * (Matrix.of fun r c => v r (C c)).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero (fun i _ => by
      rw [Matrix.of_apply, Matrix.cons_val_succ, Matrix.cons_val_zero]
      show (-1 : K) ^ (i.succ : ℕ) * 0 * _ = 0
      ring), add_zero]
    rw [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_zero, jacobianRow_fractionRelation_none, Fin.val_zero, pow_zero, one_mul,
      Fin.succAbove_zero]
    congr 1
    congr 1
    ext a b
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, Matrix.cons_val_succ, Matrix.cons_val_succ,
      extendRowByZero_sumMapSome]
  have hm := mul_mem_span_of_mem_subalgebra R hHi (Submodule.subset_span hdet)
  rw [heq, ← mul_assoc, inv_mul_cancel₀ hH, one_mul] at hm
  exact hm

theorem fittingIdeal_appendVariable [Fintype σ] (R : Subalgebra k K) (hθ : ∀ i, θ i ∈ R) (hyR : y ∈ R)
    (hy : aeval θ H * y = aeval θ P) (hH : aeval θ H ≠ 0) (hHi : (aeval θ H)⁻¹ ∈ R) (D : ℕ) :
    fittingIdeal δ R (appendVariable θ y) D = fittingIdeal δ R θ D := by
  unfold fittingIdeal
  rw [Fintype.card_option]
  by_cases hD : D ≤ Fintype.card σ + e
  · rw [show Fintype.card σ + 1 + e - D = (Fintype.card σ + e - D) + 1 by omega]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      have hsub : relationRows δ (appendVariable θ y) ⊆
          Submodule.span R (extendRowByZero '' relationRows δ θ ∪ {jacobianRow δ (appendVariable θ y) (fractionRelation P H)}) := by
        rintro _ ⟨g, hg, rfl⟩; exact jacobianRow_appendVariable_mem_span δ θ y P H R hθ hyR hy hH hHi g hg
      exact (Submodule.span_le.2 (minors_extendRowByZero_subset_span_minors δ θ y P H R hθ hyR _)) (minors_subset_span_minors_of_subset_span R hsub _ hx)
    · rw [Submodule.span_le]
      exact minors_subset_span_minors_appendVariable δ θ y P H R hy hH hHi _
  · rw [show Fintype.card σ + 1 + e - D = 0 by omega, show Fintype.card σ + e - D = 0 by omega, minors_zero,
      minors_zero]
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {e : ℕ} (δ : Fin e → Derivation ℤ k k)

theorem fittingIdeal_sum_elim_fractions {σ : Type} [Fintype σ] (R : Subalgebra k K) (θ : σ → K) (hθ : ∀ i, θ i ∈ R) (D : ℕ) :
    ∀ (q' : ℕ) (P H : Fin q' → MvPolynomial σ k), (∀ j, aeval θ (H j) ≠ 0) → (∀ j, (aeval θ (H j))⁻¹ ∈ R) →
      fittingIdeal δ R (Sum.elim θ (fun j => aeval θ (P j) / aeval θ (H j))) D = fittingIdeal δ R θ D := by
  intro q'
  induction q' with
  | zero =>
    intro P H _ _
    exact fittingIdeal_reindex δ R (Equiv.sumEmpty σ (Fin 0)).symm _ θ (by funext i; simp) D
  | succ q' ih =>
    intro P H hH hHi
    let Φ₁ : σ ⊕ Fin q' → K := Sum.elim θ (fun j => aeval θ (P j.castSucc) / aeval θ (H j.castSucc))
    have h1 : fittingIdeal δ R Φ₁ D = fittingIdeal δ R θ D :=
      ih (fun j => P j.castSucc) (fun j => H j.castSucc) (fun j => hH _) (fun j => hHi _)
    have hΦ₁ : ∀ i, Φ₁ i ∈ R := by
      intro i; cases i with
      | inl i => exact hθ i
      | inr j =>
        show aeval θ (P j.castSucc) / aeval θ (H j.castSucc) ∈ R
        rw [div_eq_mul_inv]; exact R.mul_mem (aeval_mem_of_forall_mem R hθ _) (hHi _)
    let P₁ : MvPolynomial (σ ⊕ Fin q') k := rename Sum.inl (P (Fin.last q'))
    let H₁ : MvPolynomial (σ ⊕ Fin q') k := rename Sum.inl (H (Fin.last q'))
    let y : K := aeval θ (P (Fin.last q')) / aeval θ (H (Fin.last q'))
    have eP : aeval Φ₁ P₁ = aeval θ (P (Fin.last q')) := by rw [aeval_rename]; rfl
    have eH : aeval Φ₁ H₁ = aeval θ (H (Fin.last q')) := by rw [aeval_rename]; rfl
    have hy : aeval Φ₁ H₁ * y = aeval Φ₁ P₁ := by
      rw [eP, eH]; exact mul_div_cancel₀ _ (hH _)
    have hyR : y ∈ R := by
      show aeval θ (P (Fin.last q')) / aeval θ (H (Fin.last q')) ∈ R
      rw [div_eq_mul_inv]; exact R.mul_mem (aeval_mem_of_forall_mem R hθ _) (hHi _)
    have h2 : fittingIdeal δ R (appendVariable Φ₁ y) D = fittingIdeal δ R Φ₁ D :=
      fittingIdeal_appendVariable δ Φ₁ y P₁ H₁ R hΦ₁ hyR hy (by rw [eH]; exact hH _) (by rw [eH]; exact hHi _) D
    have h3 : fittingIdeal δ R (Sum.elim θ (fun j => aeval θ (P j) / aeval θ (H j))) D = fittingIdeal δ R (appendVariable Φ₁ y) D := by
      refine fittingIdeal_reindex δ R (optionSumEquiv σ q') _ _ ?_ D
      funext o
      rcases o with _ | (i | j) <;> rfl
    rw [h3, h2, h1]

private theorem exists_eq_div_of_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : x ∈ localizationAt A p) :
    ∃ b c : A, c ∉ p ∧ x = (b : K) / c := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  have hne : ∀ {c : A}, c ∉ p → (c : K) ≠ 0 := fun {c} hc h => hc (by
    have : c = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, hc, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, c, hc, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, c, hc, rfl⟩ := hx
    obtain ⟨b', c', hc', rfl⟩ := hy
    refine ⟨b * c' + b' * c, c * c', fun h => (hp.mem_or_mem h).elim hc hc', ?_⟩
    push_cast
    rw [div_add_div _ _ (hne hc) (hne hc')]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨b, c, hc, rfl⟩ := hx
    obtain ⟨b', c', hc', rfl⟩ := hy
    refine ⟨b * b', c * c', fun h => (hp.mem_or_mem h).elim hc hc', ?_⟩
    push_cast
    rw [div_mul_div_comm]

theorem mem_of_mem_spec {q : ℕ} {θ : Fin q → K} {R : Subalgebra k K} (hR : R ∈ spec (Algebra.adjoin k (Set.range θ))) :
    ∀ i, θ i ∈ R := by
  obtain ⟨p, -, rfl⟩ := hR
  intro i
  exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem fittingIdeal_sum_elim_of_mem_spec {q q' : ℕ} (θ : Fin q → K) (θ' : Fin q' → K) (R : Subalgebra k K)
    (hR : R ∈ spec (Algebra.adjoin k (Set.range θ))) (hθ' : ∀ j, θ' j ∈ R) (D : ℕ) :
    fittingIdeal δ R (Sum.elim θ θ') D = fittingIdeal δ R θ D := by
  have hθ := mem_of_mem_spec hR
  obtain ⟨p, hp, rfl⟩ := hR
  have hfr : ∀ j, ∃ a b : Algebra.adjoin k (Set.range θ), b ∉ p ∧ θ' j = (a : K) / b :=
    fun j => exists_eq_div_of_mem_localizationAt hp (hθ' j)
  choose a b hb hab using hfr
  have hpoly : ∀ x : Algebra.adjoin k (Set.range θ), ∃ P : MvPolynomial (Fin q) k, aeval θ P = x := by
    intro x
    have h : (x : K) ∈ (aeval θ : MvPolynomial (Fin q) k →ₐ[k] K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact x.2
    exact (AlgHom.mem_range _).1 h
  choose P hP using hpoly
  have hne : ∀ j, ((b j : Algebra.adjoin k (Set.range θ)) : K) ≠ 0 := fun j h => hb j (by
    have : b j = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem)
  have key := fittingIdeal_sum_elim_fractions δ _ θ hθ D q' (fun j => P (a j)) (fun j => P (b j))
    (fun j => by rw [hP]; exact hne j)
    (fun j => by rw [hP]; exact Algebra.subset_adjoin (Or.inr ⟨b j, hb j, rfl⟩))
  rw [← key]
  congr 1
  funext c
  cases c with
  | inl i => rfl
  | inr j =>
    show θ' j = aeval θ (P (a j)) / aeval θ (P (b j))
    rw [hP, hP]; exact hab j
end

theorem fittingIdealIndependentOfPresentation (k : Type u) [Field k] : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullCubeLocalization.FittingIdealIndependentOfPresentation k := by
  intro K _ _ e s δ D _ q q' θ θ' _ _ R hR hR'
  have h1 := fittingIdeal_sum_elim_of_mem_spec δ θ θ' R hR (mem_of_mem_spec hR') D
  have h2 := fittingIdeal_sum_elim_of_mem_spec δ θ' θ R hR' (mem_of_mem_spec hR) D
  have h3 : fittingIdeal δ R (Sum.elim θ' θ) D = fittingIdeal δ R (Sum.elim θ θ') D :=
    fittingIdeal_reindex δ R (Equiv.sumComm (Fin q) (Fin q')) (Sum.elim θ' θ) (Sum.elim θ θ')
      (by funext c; cases c <;> rfl) D
  intro x hx
  unfold spanIn
  have hx' : x ∈ Submodule.span R (jacobianMinors δ θ' D) := Submodule.subset_span hx
  rw [span_jacobianMinors δ θ' D R, ← h2, h3, h1, ← span_jacobianMinors δ θ D R] at hx'
  exact hx'

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.FittingIdealLocalization
