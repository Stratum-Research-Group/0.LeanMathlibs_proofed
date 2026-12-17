import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CloserApproximation
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ}

noncomputable def monomial {B : ℕ} (J : Fin e → Fin B) : Fin e →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a => (J a : ℕ))

lemma le_degree_of_mem {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin e) R} {I : Fin e →₀ ℕ}
    (hI : I ∈ f.support) (a : Fin e) : I a ≤ f.totalDegree := by
  refine le_trans ?_ (le_totalDegree hI)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.single_le_sum (f := fun a => I a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

lemma sum_eq_degree_of_mem {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin e) R} {I : Fin e →₀ ℕ}
    (hI : I ∈ f.support) : ∑ a, I a ≤ f.totalDegree := by
  refine le_trans ?_ (le_totalDegree hI)
  rw [Finsupp.sum_fintype _ _ (by simp)]

variable (K' e) in
noncomputable def Wall {N r t m'' : ℕ} (lam : Fin t → Fin (N * r) → MvPolynomial (Fin e) (localField K'))
    (lev : Fin t → ℕ) (Δ hb : MvPolynomial (Fin e) (localField K')) (m : ℕ)
    (k : Fin t × (Fin e → Fin (m'' + 1))) : Fin N → Fin r → FunctionField K' e := fun l i' =>
  if (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'' then
    fractionalPart K' e (MvPolynomial.monomial (monomial k.2) 1) * fractionalPart K' e (lam k.1 (finProdFinEquiv (l, i'))) /
      (fractionalPart K' e Δ * fractionalPart K' e hb ^ m)
  else 0

theorem span_lift {N c r t m'' d p : ℕ} (A : Fin N → Fin r → Fin c → Fin r → FunctionField K' e)
    (lam : Fin t → Fin (N * r) → MvPolynomial (Fin e) (localField K')) (lev : Fin t → ℕ)
    (Δ hb : MvPolynomial (Fin e) (localField K')) (m : ℕ)
    (hLat : ∀ (y : Fin (N * r) → FunctionField K' e) (z : Fin (c * r) → MvPolynomial (Fin e) (localField K')),
      (∀ b, ∑ a, A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
          (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 * y a ^ p ^ d = fractionalPart K' e (z b)) →
      (∀ b, (z b).totalDegree ≤ p ^ d * m'') →
      ∃ f : Fin t → MvPolynomial (Fin e) (localField K'), (∀ i, f i ≠ 0 → (f i).totalDegree + lev i ≤ m'') ∧
        ∀ a, y a = ∑ i, fractionalPart K' e (f i) * (fractionalPart K' e (lam i a) / fractionalPart K' e Δ))
    (y : Fin N → Fin r → FunctionField K' e) (z : Fin c → Fin r → MvPolynomial (Fin e) (localField K'))
    (hz : ∀ b j, (z b j).totalDegree ≤ p ^ d * m'')
    (heq : ∀ b j, ∑ l, ∑ i', A l i' b j * (fractionalPart K' e hb ^ m * y l i') ^ p ^ d = fractionalPart K' e (z b j))
    (hhb : fractionalPart K' e hb ≠ 0) :
    y ∈ Submodule.span (localField K') (Set.range (Wall K' e lam lev Δ hb m (m'' := m''))) := by
  classical
  set e1 := (finProdFinEquiv : Fin N × Fin r ≃ Fin (N * r))
  set e2 := (finProdFinEquiv : Fin c × Fin r ≃ Fin (c * r))
  set y'' : Fin (N * r) → FunctionField K' e := fun a => fractionalPart K' e hb ^ m * y (e1.symm a).1 (e1.symm a).2
  set z'' : Fin (c * r) → MvPolynomial (Fin e) (localField K') := fun b => z (e2.symm b).1 (e2.symm b).2
  obtain ⟨f, hf, hfy⟩ := hLat y'' z'' (fun b => by
    rw [← heq (e2.symm b).1 (e2.symm b).2, ← Fintype.sum_prod_type']
    exact (e1.symm.sum_comp (fun a : Fin N × Fin r => A a.1 a.2 (e2.symm b).1 (e2.symm b).2 *
      (fractionalPart K' e hb ^ m * y a.1 a.2) ^ p ^ d)))
    (fun b => hz _ _)
  have hy : ∀ l i', y l i' = ∑ i, fractionalPart K' e (f i) * fractionalPart K' e (lam i (e1 (l, i'))) /
      (fractionalPart K' e Δ * fractionalPart K' e hb ^ m) := by
    intro l i'
    have h1 := hfy (e1 (l, i'))
    simp only [y'', Equiv.symm_apply_apply] at h1
    have h2 : y l i' = (∑ i, fractionalPart K' e (f i) * (fractionalPart K' e (lam i (e1 (l, i'))) / fractionalPart K' e Δ)) /
        fractionalPart K' e hb ^ m := by
      rw [← h1]; field_simp
    rw [h2, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _; rw [mul_div_assoc', div_div]
  set J : Fin t → (Fin e →₀ ℕ) → Fin e → Fin (m'' + 1) :=
    fun i I a => ⟨min (I a) m'', Nat.lt_succ_of_le (min_le_right _ _)⟩ with hJd
  have hJ : ∀ i, ∀ I ∈ (f i).support, (∑ a, (J i I a : ℕ)) + lev i ≤ m'' ∧ monomial (J i I) = I := by
    intro i I hI
    have hne : f i ≠ 0 := fun h0 => by simp [h0] at hI
    have hd := hf i hne
    have hIa : ∀ a, I a ≤ m'' := fun a => (le_degree_of_mem hI a).trans (by omega)
    have hJa : ∀ a, (J i I a : ℕ) = I a := fun a => by
      simp only [hJd]; exact min_eq_left (hIa a)
    refine ⟨?_, ?_⟩
    · simp only [hJa]; have := sum_eq_degree_of_mem hI; omega
    · ext a; simp [monomial, hJa]
  have key : y = ∑ i, ∑ I ∈ (f i).support,
      (f i).coeff I • Wall K' e lam lev Δ hb m (m'' := m'') (i, J i I) := by
    funext l i'
    rw [hy l i']
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_congr rfl (fun I hI => by
      rw [Wall, if_pos (hJ i I hI).1, (hJ i I hI).2])]
    conv_lhs => rw [← support_sum_monomial_coeff (f i)]
    rw [map_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl; intro I _
    have hm : MvPolynomial.monomial I ((f i).coeff I) = C ((f i).coeff I) * MvPolynomial.monomial I 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hm, map_mul, normalizedLift_C, Algebra.smul_def]; ring
  rw [key]
  apply Submodule.sum_mem; intro i _; apply Submodule.sum_mem; intro I _
  apply Submodule.smul_mem; exact Submodule.subset_span ⟨_, rfl⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers
