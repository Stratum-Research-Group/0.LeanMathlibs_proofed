import Foliation.Curves.LocalToGlobal.LocalDerivationCases

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing LocalToGlobal

section Blk

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]

def companionBlockMatrix {K : Type*} [Ring K] {t : ℕ} (q : Fin t → ℕ) (α : ∀ j, Fin (q j) → K)
    (p p' : Σ j, Fin (q j)) : K := by
  classical exact
  if p.1 = p'.1 then
    (if (p'.2 : ℕ) = p.2 + 1 then 1 else if (p.2 : ℕ) + 1 = q p.1 then -α p'.1 p'.2 else 0)
  else 0

theorem nabla_matrix_eq_companionBlockMatrix (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R) {s : ℕ}
    (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hlog : ∀ i, ∃ a, δ (u i) = a * u i) {t : ℕ}
    (v : Fin t → CotangentQuotient u hu) (q : Fin t → ℕ) (α : ∀ j, Fin (q j) → ResidueField R)
    (hrel : ∀ j, (⇑(cotangentQuotientConnection δ hδ u hu hlog))^[q j] (v j) =
      -∑ i, α j i • (⇑(cotangentQuotientConnection δ hδ u hu hlog))^[i] (v j))
    (y : (Σ j, Fin (q j)) → maximalIdeal R)
    (hy : ∀ p, toCotangentQuotient u hu (y p) = (⇑(cotangentQuotientConnection δ hδ u hu hlog))^[p.2] (v p.1)) (p : Σ j, Fin (q j)) :
    ∃ b : (Σ j, Fin (q j)) → R, (∀ p', residue R (b p') = companionBlockMatrix q α p p') ∧
      δ (y p) - ∑ p', b p' * y p' ∈ maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range u) := by
  classical
  set f := cotangentQuotientConnection δ hδ u hu hlog with hf
  let b : (Σ j, Fin (q j)) → R := fun p' => Function.surjInv residue_surjective (companionBlockMatrix q α p p')
  have hb : ∀ p', residue R (b p') = companionBlockMatrix q α p p' := fun p' =>
    Function.surjInv_eq residue_surjective _
  refine ⟨b, hb, ?_⟩
  let x : maximalIdeal R := derivationRestrictMaximalIdeal δ hδ (y p) - ∑ p', b p' • y p'
  have hx : (x : R) = δ (y p) - ∑ p', b p' * y p' := by
    simp [x, derivationRestrictMaximalIdeal, smul_eq_mul]
  rw [← hx, ← toCotangentQuotient_eq_zero_iff u hu x]
  have h1 : toCotangentQuotient u hu x = f (toCotangentQuotient u hu (y p)) - ∑ p', companionBlockMatrix q α p p' • toCotangentQuotient u hu (y p') := by
    simp only [x, map_sub, map_sum, toCotangentQuotient_smul, hb, hf, cotangentQuotientConnection_toCotangentQuotient]
  rw [h1, hy]
  simp_rw [hy]
  rw [← Function.iterate_succ_apply' (⇑f), Fintype.sum_sigma]
  obtain ⟨j, i⟩ := p
  rw [Finset.sum_eq_single j]
  · simp only [companionBlockMatrix]
    by_cases hi : (i : ℕ) + 1 < q j
    · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hi⟩ : Fin (q j))]
      · simp
      · intro i' _ hi'
        have : ¬ ((i' : ℕ) = i + 1) := fun h => hi' (Fin.ext h)
        have h2 : ¬ ((i : ℕ) + 1 = q j) := by omega
        simp [this, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hq : (i : ℕ) + 1 = q j := by have := i.2; omega
      have hne : ∀ i' : Fin (q j), ¬ ((i' : ℕ) = (i : ℕ) + 1) := fun i' h => by have := i'.2; omega
      rw [show (i : ℕ).succ = q j from hq, hrel j]
      have hne' : ∀ i' : Fin (q j), ¬ ((i' : ℕ) = q j) := fun i' h => by have := i'.2; omega
      simp only [hq, hne', if_false, if_true, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add,
        neg_add_cancel]
  · intro j' _ hj'
    simp [companionBlockMatrix, Ne.symm hj']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem exists_sum_of_mem_sq_sup_span {e s : ℕ} (N : Fin e → R) (hN : Ideal.span (Set.range N) = maximalIdeal R)
    (u : Fin s → R) {x : R} (hx : x ∈ maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range u)) :
    ∃ (g : Fin s → R) (h : Fin e → Fin e → R),
      x = ∑ i, u i * g i + ∑ i, ∑ j, N i * N j * h i j := by
  classical
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
  have hsq : maximalIdeal R ^ 2 = Ideal.span (Set.range fun ij : Fin e × Fin e => N ij.1 * N ij.2) := by
    rw [← hN, pow_two, Ideal.span_mul_span']
    congr 1
    ext z
    simp only [Set.mem_mul, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact ⟨(i, j), rfl⟩
    · rintro ⟨⟨i, j⟩, rfl⟩; exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  rw [hsq] at ha
  obtain ⟨hh, hhs⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp ha
  obtain ⟨gg, hgs⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hc
  refine ⟨gg, fun i j => hh (i, j), ?_⟩
  rw [← hhs, ← hgs, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  · rw [← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]

end Blk

end Foliation.Curves.LocalToGlobal
