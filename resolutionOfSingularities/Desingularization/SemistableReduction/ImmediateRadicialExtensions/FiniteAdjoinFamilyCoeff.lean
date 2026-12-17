import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CoeffStableSubalgebra
open scoped NNReal

namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_finset_fraction_of_essFiniteType (hfin : Algebra.EssFiniteType k K) : ∃ s0 : Finset K, ∀ z : K,
    ∃ a ∈ Algebra.adjoin k (s0 : Set K), ∃ h ∈ Algebra.adjoin k (s0 : Set K), h ≠ 0 ∧ z = a / h := by
  obtain ⟨s0, hs⟩ := hfin.cond
  refine ⟨s0, fun z => ?_⟩
  have := hs
  obtain ⟨⟨a, ⟨b, hb⟩⟩, e⟩ := IsLocalization.surj
    ((IsUnit.submonoid K).comap (algebraMap (Algebra.adjoin k (s0 : Set K)) K)) z
  have hu : IsUnit ((b : Algebra.adjoin k (s0 : Set K)) : K) := hb
  change z * (b : K) = (a : K) at e
  refine ⟨a, a.2, b, b.2, hu.ne_zero, ?_⟩
  rw [← e, mul_div_cancel_right₀ _ hu.ne_zero]

lemma eval_mem_subalgebra (B : Subalgebra k K) (Q : Polynomial K) (hQ : ∀ i, Q.coeff i ∈ B) {y : K}
    (hy : y ∈ B) : Q.eval y ∈ B := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hQ i) (Subalgebra.pow_mem _ hy i)

lemma coeff_derivative_mem (B : Subalgebra k K) (Q : Polynomial K) (hQ : ∀ i, Q.coeff i ∈ B) (i : ℕ) :
    Q.derivative.coeff i ∈ B := by
  rw [Polynomial.coeff_derivative]
  exact Subalgebra.mul_mem _ (hQ _) (Subalgebra.add_mem _ (Subalgebra.natCast_mem _ _) (Subalgebra.one_mem _))

theorem exists_finite_adjoin_familyCoeff_stable (θ : K →ₐ[k] PowerSeries K) (hconst : ∀ g, familyCoeff θ 0 g = g) {n : ℕ}
    (τ : Fin n → K) (hsep : IsSeparatingTranscendenceBasis k τ) (hpol : ∀ i, ∃ N, ∀ m, N < m → familyCoeff θ m (τ i) = 0)
    (hfin : Algebra.EssFiniteType k K) :
    ∃ T : Set K, T.Finite ∧ (∀ g : K, ∃ a ∈ Algebra.adjoin k T, ∃ h ∈ Algebra.adjoin k T, g = a / h) ∧
      ∀ g ∈ Algebra.adjoin k T, ∀ m, familyCoeff θ m g ∈ Algebra.adjoin k T := by
  classical
  obtain ⟨s0, hs0⟩ := exists_finset_fraction_of_essFiniteType hfin
  choose na hna dn hdn hdn0 hnd using hs0
  choose N hN using hpol
  set F := IntermediateField.adjoin k (Set.range τ)
  have hdiv : ∀ z : F, ∃ a ∈ Algebra.adjoin k (Set.range τ), ∃ b ∈ Algebra.adjoin k (Set.range τ),
      (z : K) = a / b := fun z => IntermediateField.mem_adjoin_iff_div.1 z.2
  choose ga hga gb hgb hgd using hdiv
  let Q : K → Polynomial K := fun y => (minpoly F y).map (algebraMap F K)
  let E1 : Set K := Set.range fun p : (Σ i : Fin n, Fin (N i + 1)) => (dn (familyCoeff θ p.2 (τ p.1)))⁻¹
  let E2 : Set K := Set.range fun p : (Σ y : s0, Fin ((minpoly F (y : K)).natDegree + 1)) =>
    (gb ((minpoly F (p.1 : K)).coeff p.2))⁻¹
  let E3 : Set K := Set.range fun y : s0 => ((Q y).derivative.eval (y : K))⁻¹
  let T : Set K := Set.range τ ∪ (s0 : Set K) ∪ E1 ∪ E2 ∪ E3
  set A := Algebra.adjoin k T with hAdef
  have hT : T.Finite := by
    refine (((Set.finite_range _).union s0.finite_toSet).union (Set.finite_range _)).union
      (Set.finite_range _) |>.union (Set.finite_range _)
  have hTA : T ⊆ A := Algebra.subset_adjoin
  have hτA : ∀ i, τ i ∈ A := fun i => hTA (by simp [T])
  have hs0A : ∀ y ∈ s0, y ∈ A := fun y hy => hTA (by simp [T, hy])
  have hE1 : ∀ x ∈ E1, x ∈ A := fun x hx => hTA (by simp only [T, Set.mem_union]; tauto)
  have hE2 : ∀ x ∈ E2, x ∈ A := fun x hx => hTA (by simp only [T, Set.mem_union]; tauto)
  have hE3 : ∀ x ∈ E3, x ∈ A := fun x hx => hTA (by simp only [T, Set.mem_union]; tauto)
  have hadj0 : Algebra.adjoin k (s0 : Set K) ≤ A := Algebra.adjoin_le fun y hy => hs0A y hy
  have hτS : ∀ i, τ i ∈ coeffStableSubalgebra θ A := fun i m => by
    by_cases hm : N i < m
    · rw [hN i m hm]; exact Subalgebra.zero_mem _
    · set c := familyCoeff θ m (τ i)
      rw [hnd c, div_eq_mul_inv]
      refine Subalgebra.mul_mem _ (hadj0 (hna c)) (hE1 _ ⟨⟨i, ⟨m, by omega⟩⟩, rfl⟩)
  have hadjτ : Algebra.adjoin k (Set.range τ) ≤ coeffStableSubalgebra θ A :=
    Algebra.adjoin_le (Set.range_subset_iff.2 hτS)
  have hQc : ∀ y ∈ s0, ∀ j, (Q y).coeff j ∈ coeffStableSubalgebra θ A := by
    intro y hy j
    simp only [Q, Polynomial.coeff_map]
    by_cases hj : j ≤ (minpoly F y).natDegree
    · set z := (minpoly F y).coeff j
      rw [IntermediateField.algebraMap_apply, hgd z, div_eq_mul_inv]
      refine Subalgebra.mul_mem _ (hadjτ (hga z)) (inv_mem_coeffStableSubalgebra θ hconst A (hadjτ (hgb z)) ?_)
      exact hE2 _ ⟨⟨⟨y, hy⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩, rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact Subalgebra.zero_mem _
  have hs0S : ∀ y ∈ s0, y ∈ coeffStableSubalgebra θ A := by
    intro y hy
    have hsy : IsSeparable F y := hsep.2 y
    have h1 : (Q y).eval y = 0 := by
      simp only [Q]; rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    have h2 : (Q y).derivative.eval y ≠ 0 := by
      simp only [Q]
      rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hsy.aeval_derivative_ne_zero (minpoly.aeval F y)
    exact mem_coeffStableSubalgebra_of_simple_root θ hconst A (Q y) y h1 h2 (hE3 _ ⟨⟨y, hy⟩, rfl⟩) (hs0A y hy) (hQc y hy)
  have hadjs : Algebra.adjoin k (s0 : Set K) ≤ coeffStableSubalgebra θ A := Algebra.adjoin_le fun y hy => hs0S y hy
  have hTS : T ⊆ coeffStableSubalgebra θ A := by
    intro x hx
    simp only [T, Set.mem_union] at hx
    rcases hx with (((⟨i, rfl⟩ | hx) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨y, rfl⟩
    · exact hτS i
    · exact hs0S x hx
    · exact inv_mem_coeffStableSubalgebra θ hconst A (hadjs (hdn _)) (hE1 _ ⟨p, rfl⟩)
    · exact inv_mem_coeffStableSubalgebra θ hconst A (hadjτ (hgb _)) (hE2 _ ⟨p, rfl⟩)
    · refine inv_mem_coeffStableSubalgebra θ hconst A ?_ (hE3 _ ⟨y, rfl⟩)
      exact eval_mem_subalgebra _ _ (coeff_derivative_mem _ _ (hQc y y.2)) (hs0S y y.2)
  have hAS : A ≤ coeffStableSubalgebra θ A := Algebra.adjoin_le hTS
  refine ⟨T, hT, fun g => ⟨na g, hadj0 (hna g), dn g, hadj0 (hdn g), hnd g⟩, fun g hg m => hAS hg m⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries
