import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MinimalDistance
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ}

noncomputable def exponentVector {B : ℕ} (J : Fin e → Fin B) : Fin e →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a => (J a : ℕ))

lemma le_totalDegree_of_mem_support {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin e) R} {I : Fin e →₀ ℕ}
    (hI : I ∈ f.support) (a : Fin e) : I a ≤ f.totalDegree := by
  refine le_trans ?_ (le_totalDegree hI)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.single_le_sum (f := fun a => I a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

lemma sum_le_totalDegree_of_mem_support {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin e) R} {I : Fin e →₀ ℕ}
    (hI : I ∈ f.support) : ∑ a, I a ≤ f.totalDegree := by
  refine le_trans ?_ (le_totalDegree hI)
  rw [Finsupp.sum_fintype _ _ (by simp)]

variable (K' e) in
noncomputable def residueMonomialQuotient {N r t m'' : ℕ} (lam : Fin t → Fin (N * r) → MvPolynomial (Fin e) (residueField K'))
    (lev : Fin t → ℕ) (Δ hb : MvPolynomial (Fin e) (residueField K')) (m : ℕ)
    (k : Fin t × (Fin e → Fin (m'' + 1))) : Fin N → Fin r → ResidueFunctionField K' e := fun l i' =>
  if (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'' then
    toResidueFunctionField K' e (monomial (exponentVector k.2) 1) * toResidueFunctionField K' e (lam k.1 (finProdFinEquiv (l, i'))) /
      (toResidueFunctionField K' e Δ * toResidueFunctionField K' e hb ^ m)
  else 0

theorem mem_span_residueMonomialQuotient {N c r t m'' d p : ℕ} (A : Fin N → Fin r → Fin c → Fin r → ResidueFunctionField K' e)
    (lam : Fin t → Fin (N * r) → MvPolynomial (Fin e) (residueField K')) (lev : Fin t → ℕ)
    (Δ hb : MvPolynomial (Fin e) (residueField K')) (m : ℕ)
    (hLat : ∀ (y : Fin (N * r) → ResidueFunctionField K' e) (z : Fin (c * r) → MvPolynomial (Fin e) (residueField K')),
      (∀ b, ∑ a, A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
          (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 * y a ^ p ^ d = toResidueFunctionField K' e (z b)) →
      (∀ b, (z b).totalDegree ≤ p ^ d * m'') →
      ∃ f : Fin t → MvPolynomial (Fin e) (residueField K'), (∀ i, f i ≠ 0 → (f i).totalDegree + lev i ≤ m'') ∧
        ∀ a, y a = ∑ i, toResidueFunctionField K' e (f i) * (toResidueFunctionField K' e (lam i a) / toResidueFunctionField K' e Δ))
    (y : Fin N → Fin r → ResidueFunctionField K' e) (z : Fin c → Fin r → MvPolynomial (Fin e) (residueField K'))
    (hz : ∀ b j, (z b j).totalDegree ≤ p ^ d * m'')
    (heq : ∀ b j, ∑ l, ∑ i', A l i' b j * (toResidueFunctionField K' e hb ^ m * y l i') ^ p ^ d = toResidueFunctionField K' e (z b j))
    (hhb : toResidueFunctionField K' e hb ≠ 0) :
    y ∈ Submodule.span (residueField K') (Set.range (residueMonomialQuotient K' e lam lev Δ hb m (m'' := m''))) := by
  classical
  set e1 := (finProdFinEquiv : Fin N × Fin r ≃ Fin (N * r))
  set e2 := (finProdFinEquiv : Fin c × Fin r ≃ Fin (c * r))
  set y'' : Fin (N * r) → ResidueFunctionField K' e := fun a => toResidueFunctionField K' e hb ^ m * y (e1.symm a).1 (e1.symm a).2
  set z'' : Fin (c * r) → MvPolynomial (Fin e) (residueField K') := fun b => z (e2.symm b).1 (e2.symm b).2
  obtain ⟨f, hf, hfy⟩ := hLat y'' z'' (fun b => by
    rw [← heq (e2.symm b).1 (e2.symm b).2, ← Fintype.sum_prod_type']
    exact (e1.symm.sum_comp (fun a : Fin N × Fin r => A a.1 a.2 (e2.symm b).1 (e2.symm b).2 *
      (toResidueFunctionField K' e hb ^ m * y a.1 a.2) ^ p ^ d)))
    (fun b => hz _ _)
  have hy : ∀ l i', y l i' = ∑ i, toResidueFunctionField K' e (f i) * toResidueFunctionField K' e (lam i (e1 (l, i'))) /
      (toResidueFunctionField K' e Δ * toResidueFunctionField K' e hb ^ m) := by
    intro l i'
    have h1 := hfy (e1 (l, i'))
    simp only [y'', Equiv.symm_apply_apply] at h1
    have h2 : y l i' = (∑ i, toResidueFunctionField K' e (f i) * (toResidueFunctionField K' e (lam i (e1 (l, i'))) / toResidueFunctionField K' e Δ)) /
        toResidueFunctionField K' e hb ^ m := by
      rw [← h1]; field_simp
    rw [h2, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _; rw [mul_div_assoc', div_div]
  set J : Fin t → (Fin e →₀ ℕ) → Fin e → Fin (m'' + 1) :=
    fun i I a => ⟨min (I a) m'', Nat.lt_succ_of_le (min_le_right _ _)⟩ with hJd
  have hJ : ∀ i, ∀ I ∈ (f i).support, (∑ a, (J i I a : ℕ)) + lev i ≤ m'' ∧ exponentVector (J i I) = I := by
    intro i I hI
    have hne : f i ≠ 0 := fun h0 => by simp [h0] at hI
    have hd := hf i hne
    have hIa : ∀ a, I a ≤ m'' := fun a => (le_totalDegree_of_mem_support hI a).trans (by omega)
    have hJa : ∀ a, (J i I a : ℕ) = I a := fun a => by
      simp only [hJd]; exact min_eq_left (hIa a)
    refine ⟨?_, ?_⟩
    · simp only [hJa]; have := sum_le_totalDegree_of_mem_support hI; omega
    · ext a; simp [exponentVector, hJa]
  have key : y = ∑ i, ∑ I ∈ (f i).support,
      (f i).coeff I • residueMonomialQuotient K' e lam lev Δ hb m (m'' := m'') (i, J i I) := by
    funext l i'
    rw [hy l i']
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_congr rfl (fun I hI => by
      rw [residueMonomialQuotient, if_pos (hJ i I hI).1, (hJ i I hI).2])]
    conv_lhs => rw [← support_sum_monomial_coeff (f i)]
    rw [map_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl; intro I _
    have hm : monomial I ((f i).coeff I) = C ((f i).coeff I) * monomial I 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hm, map_mul, toResidueFunctionField_C, Algebra.smul_def]; ring
  rw [key]
  apply Submodule.sum_mem; intro i _; apply Submodule.sum_mem; intro I _
  apply Submodule.smul_mem; exact Submodule.subset_span ⟨_, rfl⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints
