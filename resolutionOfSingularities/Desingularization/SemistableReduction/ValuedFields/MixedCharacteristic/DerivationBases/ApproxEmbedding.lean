import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.PowerDifferenceValuation
open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

def HasOpNormLe (v : Valuation K ℝ≥0) (S : Module.End k K) (M : ℝ≥0) : Prop := ∀ h, v (S h) ≤ M * v h

open scoped IsMulCommutative in
noncomputable def eval {n : ℕ} (T : Fin n → Module.End k K) (hc : ∀ i j, T i * T j = T j * T i) :
    MvPolynomial (Fin n) k →ₐ[k] Module.End k K :=
  have : IsMulCommutative (Algebra.adjoin k (Set.range T)) :=
    Algebra.isMulCommutative_adjoin k (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact hc i j)
  (Algebra.adjoin k (Set.range T)).val.comp
    (MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

theorem eval_X {n : ℕ} (T : Fin n → Module.End k K) (hc : ∀ i j, T i * T j = T j * T i) (i : Fin n) :
    eval T hc (MvPolynomial.X i) = T i := by
  simp [eval]

theorem eval_aeval {n : ℕ} (T : Fin n → Module.End k K) (hc : ∀ i j, T i * T j = T j * T i) (i : Fin n)
    (P : k[X]) : eval T hc (aeval (MvPolynomial.X i) P) = aeval (T i) P := by
  have key : (eval T hc).comp (aeval (MvPolynomial.X i : MvPolynomial (Fin n) k)) = aeval (T i) := by
    apply Polynomial.algHom_ext
    simp [eval_X]
  exact congrArg (fun f : k[X] →ₐ[k] Module.End k K => f P) key

structure ApproxEmbedding (v : Valuation K ℝ≥0) (g : K) (ε : ℝ≥0) (S : Module.End k K) (c : k) (M : ℝ≥0) : Prop where
  one_le : 1 ≤ M
  c_le : v (algebraMap k K c) ≤ 1
  op : HasOpNormLe v S M
  app : v (S g - c • g) ≤ ε * M * v g

variable {v : Valuation K ℝ≥0} {g : K} {ε : ℝ≥0}

theorem ApproxEmbedding.one : ApproxEmbedding v g ε (1 : Module.End k K) 1 1 :=
  ⟨le_refl _, by simp, fun h => by simp, by simp⟩

theorem ApproxEmbedding.mul {S₁ S₂ : Module.End k K} {c₁ c₂ : k} {M₁ M₂ : ℝ≥0} (h₁ : ApproxEmbedding v g ε S₁ c₁ M₁)
    (h₂ : ApproxEmbedding v g ε S₂ c₂ M₂) : ApproxEmbedding v g ε (S₁ * S₂) (c₁ * c₂) (M₁ * M₂) := by
  refine ⟨one_le_mul h₁.one_le h₂.one_le, ?_, fun h => ?_, ?_⟩
  · rw [map_mul, map_mul]; exact mul_le_one' h₁.c_le h₂.c_le
  · rw [Module.End.mul_apply]
    calc v (S₁ (S₂ h)) ≤ M₁ * v (S₂ h) := h₁.op _
      _ ≤ M₁ * (M₂ * v h) := by gcongr; exact h₂.op h
      _ = M₁ * M₂ * v h := by ring
  · have hk : (S₁ * S₂) g - (c₁ * c₂) • g = S₁ (S₂ g - c₂ • g) + c₂ • (S₁ g - c₁ • g) := by
      rw [Module.End.mul_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm c₂ c₁]; abel
    rw [hk]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · calc v (S₁ (S₂ g - c₂ • g)) ≤ M₁ * v (S₂ g - c₂ • g) := h₁.op _
        _ ≤ M₁ * (ε * M₂ * v g) := by gcongr; exact h₂.app
        _ = ε * (M₁ * M₂) * v g := by ring
    · rw [Algebra.smul_def, map_mul]
      calc v (algebraMap k K c₂) * v (S₁ g - c₁ • g) ≤ 1 * (ε * M₁ * v g) := by
            gcongr
            · exact h₂.c_le
            · exact h₁.app
        _ = ε * (M₁ * 1) * v g := by ring
        _ ≤ ε * (M₁ * M₂) * v g := by gcongr; exact h₂.one_le

theorem ApproxEmbedding.prod {R : Type*} [CommRing R] [Algebra k R] (φ : R →ₐ[k] Module.End k K) {ι : Type*}
    (s : Finset ι) (f : ι → R) (c : ι → k) (M : ι → ℝ≥0) (h : ∀ i ∈ s, ApproxEmbedding v g ε (φ (f i)) (c i) (M i)) :
    ApproxEmbedding v g ε (φ (∏ i ∈ s, f i)) (∏ i ∈ s, c i) (∏ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ApproxEmbedding.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, map_mul]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
