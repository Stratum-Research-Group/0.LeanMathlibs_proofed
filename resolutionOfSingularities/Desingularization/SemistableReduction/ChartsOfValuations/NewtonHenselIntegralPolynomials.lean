import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.Charts.IntegralPolynomials

section
variable {k : Type u} [Field k]

theorem derivation_aeval_eq_sum_pderiv {σ : Type*} [Fintype σ] {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M] (D : Derivation k A M) (s : σ → A)
    (p : MvPolynomial σ k) :
    D (MvPolynomial.aeval s p) = ∑ o, MvPolynomial.aeval s (MvPolynomial.pderiv o p) • D (s o) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq, Finset.sum_add_distrib, add_smul]
  | mul_X p n h =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, map_add, map_mul, smul_eq_mul,
      MvPolynomial.aeval_X, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, Pi.single_apply]
    congr 1
    simp only [apply_ite (MvPolynomial.aeval s), map_one, map_zero, ite_smul, one_smul, zero_smul,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end

section
variable {F : Type u} [Field F] (v : Valuation F ℝ≥0)

theorem valuation_prod_sub_prod_le {α : Type*} (s : Finset α) (f g : α → F) (ε : ℝ≥0) (hf : ∀ i ∈ s, v (f i) ≤ 1)
    (hg : ∀ i ∈ s, v (g i) ≤ 1) (h : ∀ i ∈ s, v (f i - g i) ≤ ε) :
    v (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    have hgs : v (∏ i ∈ s, g i) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one' fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [e]
    refine Valuation.map_add_le v ?_ ?_
    · rw [map_mul]
      exact (mul_le_mul' (hf a (Finset.mem_insert_self a s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)) (fun i hi => h i (Finset.mem_insert_of_mem hi)))).trans
        (by rw [one_mul])
    · rw [map_mul]
      exact (mul_le_mul' (h a (Finset.mem_insert_self a s)) hgs).trans (by rw [mul_one])

theorem valuation_det_sub_le {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n F) (ε : ℝ≥0)
    (hA : ∀ i j, v (A i j) ≤ 1) (hB : ∀ i j, v (B i j) ≤ 1) (h : ∀ i j, v (A i j - B i j) ≤ ε) :
    v (A.det - B.det) ≤ ε := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le v fun σ _ => ?_
  rw [← mul_sub, map_mul]
  have hs : v ((Equiv.Perm.sign σ : ℤ) : F) ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  exact (mul_le_mul' hs (valuation_prod_sub_prod_le v _ _ _ ε (fun i _ => hA _ _) (fun i _ => hB _ _)
    (fun i _ => h _ _))).trans (by rw [one_mul])

noncomputable def integralPolynomials (σ : Type*) : Subring (MvPolynomial σ F) := (MvPolynomial.map v.integer.subtype).range

theorem mem_integralPolynomials_iff {σ : Type*} {p : MvPolynomial σ F} : p ∈ integralPolynomials v σ ↔ ∀ d, v (p.coeff d) ≤ 1 := by
  constructor
  · rintro ⟨q, rfl⟩ d; rw [MvPolynomial.coeff_map]; exact (q.coeff d).2
  · intro h
    have : p ∈ Set.range (MvPolynomial.map v.integer.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      exact ⟨⟨_, h n⟩, rfl⟩
    exact this

theorem C_mem_integralPolynomials_of_le_one {σ : Type*} {c : F} (hc : v c ≤ 1) : MvPolynomial.C c ∈ integralPolynomials v σ :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by simp⟩

theorem X_mem_integralPolynomials {σ : Type*} (i : σ) : MvPolynomial.X i ∈ integralPolynomials v σ := ⟨MvPolynomial.X i, by simp⟩

theorem rename_mem_integralPolynomials {σ τ : Type*} (f : σ → τ) {p : MvPolynomial σ F} (hp : p ∈ integralPolynomials v σ) :
    MvPolynomial.rename f p ∈ integralPolynomials v τ := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨MvPolynomial.rename f q, MvPolynomial.map_rename _ _ _⟩

theorem aeval_mem_integralPolynomials {k : Type u} [Field k] [Algebra k F] (hv : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    {σ τ : Type*} (S : σ → MvPolynomial τ F) (hS : ∀ i, S i ∈ integralPolynomials v τ) (p : MvPolynomial σ k) :
    MvPolynomial.aeval S p ∈ integralPolynomials v τ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply]
    refine C_mem_integralPolynomials_of_le_one v ?_
    by_cases ha : a = 0
    · simp [ha]
    · exact (hv a ha).le
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p n h => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem h (hS n)

end

section
variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

theorem mem_henselization_top (a : F) : a ∈ Desingularization.henselization v (⊤ : IntermediateField k F) := by
  refine ⟨?_, fun ε hε => ⟨a, trivial, by simpa using hε⟩⟩
  exact isSeparable_algebraMap (F := (⊤ : IntermediateField k F)) (K := F) ⟨a, trivial⟩

theorem exists_eval_eq_zero_near_of_fintype (hH : Desingularization.SemistableReduction.ImmediateExtensions.NewtonHenselSquareSystem k F v) {σ : Type} [Fintype σ] [DecidableEq σ]
    (G : σ → MvPolynomial σ F) (X₀ : σ → F) (δ : ℝ≥0) (hG : ∀ i d, v ((G i).coeff d) ≤ 1)
    (hX : ∀ j, v (X₀ j) ≤ 1) (hE : ∀ i, v (MvPolynomial.eval X₀ (G i)) ≤ δ)
    (hδ : δ < v (Matrix.det (Matrix.of fun i j => MvPolynomial.eval X₀ (MvPolynomial.pderiv j (G i)))) ^ 2) :
    ∃ X : σ → F, (∀ i, MvPolynomial.eval X (G i) = 0) ∧ ∀ j, v (X j - X₀ j) *
      v (Matrix.det (Matrix.of fun i j => MvPolynomial.eval X₀ (MvPolynomial.pderiv j (G i)))) ≤ δ := by
  classical
  set e := Fintype.equivFin σ
  set Mx := Matrix.of fun i j => MvPolynomial.eval X₀ (MvPolynomial.pderiv j (G i)) with hMx
  have hJ : Mx.det = Matrix.det (Matrix.of fun i j => MvPolynomial.eval (X₀ ∘ e.symm)
      (MvPolynomial.pderiv j (MvPolynomial.rename e (G (e.symm i))))) := by
    rw [← Matrix.det_reindex_self e Mx]
    congr 1
    ext i j
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, hMx, Equiv.symm_apply_apply]
    rw [MvPolynomial.pderiv_rename e.injective, MvPolynomial.eval_rename]
    rw [show (X₀ ∘ e.symm) ∘ e = X₀ from by ext x; simp]
  have hc : ∀ i d, v ((MvPolynomial.rename e (G (e.symm i))).coeff d) ≤ 1 := fun i =>
    (mem_integralPolynomials_iff v).1 (rename_mem_integralPolynomials v e ((mem_integralPolynomials_iff v).2 (hG _)))
  obtain ⟨X, -, hX0, -, hXd, -⟩ := hH ⊤ (Fintype.card σ) (fun i => MvPolynomial.rename e (G (e.symm i)))
    (X₀ ∘ e.symm) _ (fun i d => ⟨mem_henselization_top v _, hc i d⟩) (fun j => ⟨mem_henselization_top v _, hX _⟩) rfl
    (fun i => by
      rw [← hJ]
      refine lt_of_le_of_lt ?_ hδ
      rw [MvPolynomial.eval_rename]
      have : X₀ ∘ e.symm ∘ e = X₀ := by ext x; simp
      rw [Function.comp_assoc, this]; exact hE _)
  refine ⟨X ∘ e, fun i => ?_, fun j => ?_⟩
  · have := hX0 (e i)
    rwa [MvPolynomial.eval_rename, Equiv.symm_apply_apply] at this
  · have := hXd δ (fun i => by
      rw [MvPolynomial.eval_rename]
      have : X₀ ∘ e.symm ∘ e = X₀ := by ext x; simp
      rw [Function.comp_assoc, this]; exact hE _) (e j)
    rw [← hJ] at this
    simpa using this
end
end Desingularization.SemistableReduction.Charts.IntegralPolynomials
