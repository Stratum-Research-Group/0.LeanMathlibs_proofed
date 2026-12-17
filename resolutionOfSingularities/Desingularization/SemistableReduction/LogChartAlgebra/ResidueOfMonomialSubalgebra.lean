import Desingularization.SemistableReduction.LogChartAlgebra.SeparablePolynomialOfEtaleInclusion
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SeparablePresentations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts IsLocalRing Polynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (b : Fin r → ℤ) (n : ℕ) :
    laurentMonomial e ((n : ℤ) • b) = laurentMonomial e b ^ n := by
  induction n with
  | zero => simp [laurentMonomial_zero]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, laurentMonomial_add, ih, pow_succ]

theorem laurentMonomial_sum {r : ℕ} (e : Fin r → Kˣ) {ι : Type*} (s : Finset ι) (b : ι → Fin r → ℤ) :
    laurentMonomial e (∑ l ∈ s, b l) = ∏ l ∈ s, laurentMonomial e (b l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, laurentMonomial_add, ih]

theorem laurentMonomial_sum_mul_prod_neg_toNat {r s : ℕ} (e : Fin r → Kˣ) (g : Fin s → Fin r → ℤ) (m : Fin s → ℤ) :
    laurentMonomial e (∑ l, m l • g l) * ∏ l, laurentMonomial e (g l) ^ (-m l).toNat = ∏ l, laurentMonomial e (g l) ^ (m l).toNat := by
  simp only [← laurentMonomial_nsmul, ← laurentMonomial_sum, ← laurentMonomial_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← add_smul]
  congr 1
  have := Int.toNat_sub_toNat_neg (m l)
  omega

theorem residue_monomialSubalgebra_mem (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} [IsLocalRing R] {r c d s : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (g : Fin s → Fin r → ℤ)
    (hPR : monomialSubalgebra (k := k) e Q y W ≤ R) (hg : ∀ l, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e (g l)))
    (hF : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) → ∃ m : Fin s → ℤ, a = ∑ l, m l • g l)
    (T : Subfield (ResidueField R))
    (hT : ∀ x (hx : x ∈ R), x ∈ Algebra.adjoin k (Set.range (fun l => laurentMonomial e (g l)) ∪ Set.range y ∪
      Set.range W) → residue R ⟨x, hx⟩ ∈ T)
    (a : monomialSubalgebra (k := k) e Q y W) : residue R (Subalgebra.inclusion hPR a) ∈ T := by
  classical
  have key : ∀ x, x ∈ Algebra.adjoin k ({f | ∃ a ∈ Q, f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W) →
      ∃ h : x ∈ R, residue R ⟨x, h⟩ ∈ T := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have hxR : x ∈ R := hPR (Algebra.subset_adjoin hx)
      refine ⟨hxR, ?_⟩
      rcases hx with (⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · by_cases hu : Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a)
        · obtain ⟨m, rfl⟩ := hF _ ha hu
          let v : Fin s → R := fun l => ⟨laurentMonomial e (g l), (hg l).1⟩
          have hv : ∀ l, residue R (v l) ≠ 0 := by
            intro l
            rw [Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not, ← hB.isU_iff]
            exact hg l
          have hT' : ∀ l, residue R (v l) ∈ T := fun l =>
            hT _ _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩)))
          have heq : (⟨laurentMonomial e (∑ l, m l • g l), hxR⟩ : R) * ∏ l, v l ^ (-m l).toNat =
              ∏ l, v l ^ (m l).toNat := by
            apply Subtype.ext
            push_cast
            exact laurentMonomial_sum_mul_prod_neg_toNat e g m
          have h2 := congrArg (residue R) heq
          rw [map_mul, map_prod, map_prod] at h2
          simp only [map_pow] at h2
          rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hv l)) h2]
          exact T.div_mem (T.prod_mem fun l _ => T.pow_mem (hT' l) _)
            (T.prod_mem fun l _ => T.pow_mem (hT' l) _)
        · rw [(residue_eq_zero_iff _).2 ?_]
          · exact T.zero_mem
          rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
          exact hu
      · exact hT _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
      · exact hT _ _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    | algebraMap c => exact ⟨R.algebraMap_mem c, hT _ _ (Subalgebra.algebraMap_mem _ c)⟩
    | add x z _ _ hx hz =>
      obtain ⟨hx, hx'⟩ := hx
      obtain ⟨hz, hz'⟩ := hz
      refine ⟨R.add_mem hx hz, ?_⟩
      have : (⟨x + z, R.add_mem hx hz⟩ : R) = ⟨x, hx⟩ + ⟨z, hz⟩ := rfl
      rw [this, map_add]
      exact T.add_mem hx' hz'
    | mul x z _ _ hx hz =>
      obtain ⟨hx, hx'⟩ := hx
      obtain ⟨hz, hz'⟩ := hz
      refine ⟨R.mul_mem hx hz, ?_⟩
      have : (⟨x * z, R.mul_mem hx hz⟩ : R) = ⟨x, hx⟩ * ⟨z, hz⟩ := rfl
      rw [this, map_mul]
      exact T.mul_mem hx' hz'
  obtain ⟨h, h'⟩ := key a a.2
  exact h'

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SeparablePresentations
