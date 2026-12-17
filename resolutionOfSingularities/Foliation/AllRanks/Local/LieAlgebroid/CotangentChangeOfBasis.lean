import Foliation.AllRanks.Local.LieAlgebroid.RationalPartsOfIsotropy

universe u v

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Matrix

section Alg

set_option linter.overlappingInstances false

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R] [IsLocalRing R]

theorem sum_mul_mem_maximalIdeal_sq {ι : Type*} [Fintype ι] (x y : ι → R) (hx : ∀ q, x q ∈ maximalIdeal R)
    (hy : ∀ q, y q ∈ maximalIdeal R) : ∑ q, x q * y q ∈ maximalIdeal R ^ 2 :=
  Ideal.sum_mem _ fun q _ => by rw [pow_two]; exact Ideal.mul_mem_mul (hx q) (hy q)

theorem mulVec_mem_maximalIdeal_sq {ι κ : Type*} [Fintype κ] (M : Matrix ι κ R) (v : κ → R)
    (hv : ∀ q, v q ∈ maximalIdeal R ^ 2) (i : ι) : (M *ᵥ v) i ∈ maximalIdeal R ^ 2 :=
  Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ (hv q)

variable [IsRegularLocalRing R]

theorem isotropyMatrices_changeBasis (TT : Submodule R (Derivation k R R)) {s c : ℕ} (X' : Fin s → Derivation k R R)
    (f : Fin c → R) (a : Fin s → Fin c → Fin c → R) (hcc : Statement.RationalCharts.IsInvariantCotangentBasis TT f)
    (hii : ∀ t, Statement.RationalCharts.IsSingularDerivationIn TT (X' t))
    (hrel : ∀ t i, X' t (f i) - ∑ l, a t i l * f l ∈ maximalIdeal R ^ 2)
    (htang : ∀ X ∈ TT, ∀ z ∈ maximalIdeal R, X z ∈ maximalIdeal R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → R) (hspan : Ideal.span (Set.range u) = maximalIdeal R)
    (hdim : (((Fintype.card ι : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim R) :
    ∃ (P : Matrix (Fin c) ι R) (P' : Matrix ι (Fin c) R),
      (∀ i i', (P * P') i i' - (1 : Matrix (Fin c) (Fin c) R) i i' ∈ maximalIdeal R) ∧
      (∀ q q', (P' * P) q q' - (1 : Matrix ι ι R) q q' ∈ maximalIdeal R) ∧
      ∀ t (N : Matrix ι ι R), (∀ q, X' t (u q) = ∑ q', N q q' * u q') →
        ∀ i q', (P * N - Matrix.of (a t) * P) i q' ∈ maximalIdeal R := by
  classical
  have hu : ∀ q, u q ∈ maximalIdeal R := fun q => hspan ▸ Ideal.subset_span ⟨q, rfl⟩

  have hP : ∀ i, ∃ p : ι → R, ∑ q, p q • u q = f i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun R).1
      (show f i ∈ Ideal.span (Set.range u) by rw [hspan]; exact (hcc.1 i).1)
  choose P hPe using hP
  have hPf : ∀ i, f i = ((Matrix.of P) *ᵥ u) i := fun i => by
    rw [← hPe i]; simp [Matrix.mulVec, dotProduct, smul_eq_mul]

  have hP' : ∀ q, ∃ b : Fin c → R, u q - ∑ i, b i * f i ∈ maximalIdeal R ^ 2 := fun q =>
    hcc.2.1 (u q) ⟨hu q, fun X hX => htang X hX _ (hu q)⟩
  choose P' hP'e using hP'
  have hP'f : ∀ q, u q - ((Matrix.of P') *ᵥ f) q ∈ maximalIdeal R ^ 2 := fun q => by
    simpa [Matrix.mulVec, dotProduct] using hP'e q
  refine ⟨Matrix.of P, Matrix.of P', ?_, ?_, ?_⟩
  · intro i
    have hsq : ∑ i', ((Matrix.of P * Matrix.of P') i i' - (1 : Matrix (Fin c) (Fin c) R) i i') * f i' ∈
        maximalIdeal R ^ 2 := by
      have e : ∑ i', ((Matrix.of P * Matrix.of P') i i' - (1 : Matrix (Fin c) (Fin c) R) i i') * f i' =
          -((Matrix.of P) *ᵥ (fun q => u q - ((Matrix.of P') *ᵥ f) q)) i := by
        have e1 : ∑ i', ((Matrix.of P * Matrix.of P') i i' - (1 : Matrix (Fin c) (Fin c) R) i i') * f i' =
            ((Matrix.of P * Matrix.of P' - 1) *ᵥ f) i := rfl
        rw [e1, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
        have e2 : (fun q => u q - ((Matrix.of P') *ᵥ f) q) = u - (Matrix.of P') *ᵥ f := rfl
        rw [e2, Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, ← hPf i]; ring
      rw [e]
      exact (Ideal.neg_mem_iff _).2 (mulVec_mem_maximalIdeal_sq _ _ hP'f i)
    exact hcc.2.2 _ hsq
  · intro q
    have hsq : ∑ q', ((Matrix.of P' * Matrix.of P) q q' - (1 : Matrix ι ι R) q q') * u q' ∈ maximalIdeal R ^ 2 := by
      have e1 : ∑ q', ((Matrix.of P' * Matrix.of P) q q' - (1 : Matrix ι ι R) q q') * u q' =
          ((Matrix.of P' * Matrix.of P - 1) *ᵥ u) q := rfl
      have e3 : (Matrix.of P) *ᵥ u = f := funext fun i => (hPf i).symm
      rw [e1, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, e3, Pi.sub_apply]
      have := hP'f q
      rw [← Ideal.neg_mem_iff, neg_sub]; exact this
    exact coefficients_mem_maximalIdeal_of_sum_mem_sq u hspan hdim _ hsq
  · intro t N hN i
    have e3 : (Matrix.of P) *ᵥ u = f := funext fun i => (hPf i).symm
    have hsq : ∑ q', (Matrix.of P * N - Matrix.of (a t) * Matrix.of P) i q' * u q' ∈ maximalIdeal R ^ 2 := by
      have e1 : ∑ q', (Matrix.of P * N - Matrix.of (a t) * Matrix.of P) i q' * u q' =
          ((Matrix.of P * N - Matrix.of (a t) * Matrix.of P) *ᵥ u) i := rfl
      have hXf : X' t (f i) = ∑ q, X' t (P i q) * u q + ((Matrix.of P) *ᵥ (N *ᵥ u)) i := by
        rw [← hPe i, map_sum]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul, Derivation.leibniz,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hN q]; ring
      have e2 : ((Matrix.of P * N - Matrix.of (a t) * Matrix.of P) *ᵥ u) i =
          (X' t (f i) - ∑ l, a t i l * f l) - ∑ q, X' t (P i q) * u q := by
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e3, Pi.sub_apply, hXf]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        ring
      rw [e1, e2]
      exact Ideal.sub_mem _ (hrel t i) (sum_mul_mem_maximalIdeal_sq _ _ (fun q => (hii t).2 _) hu)
    exact coefficients_mem_maximalIdeal_of_sum_mem_sq u hspan hdim _ hsq

end Alg

section Map

variable {R : Type*} [CommRing R] [IsLocalRing R] {L : Type*} [CommRing L]

theorem matrix_map_eq_of_sub_mem_maximalIdeal {ι κ : Type*} (φ : R →+* L) (hφ : ∀ x ∈ maximalIdeal R, φ x = 0)
    (A B : Matrix ι κ R) (h : ∀ i j, A i j - B i j ∈ maximalIdeal R) : A.map φ = B.map φ := by
  ext i j
  have := hφ _ (h i j)
  rw [_root_.map_sub, sub_eq_zero] at this
  simpa using this

theorem matrix_conj_map_residue {s c : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : R →+* L)
    (hφ : ∀ x ∈ maximalIdeal R, φ x = 0) (P : Matrix (Fin c) ι R) (P' : Matrix ι (Fin c) R)
    (h1 : ∀ i i', (P * P') i i' - (1 : Matrix (Fin c) (Fin c) R) i i' ∈ maximalIdeal R)
    (A : Fin s → Matrix (Fin c) (Fin c) R) (N : Fin s → Matrix ι ι R)
    (h3 : ∀ t i q', (P * N t - A t * P) i q' ∈ maximalIdeal R) (C : Fin s → L) :
    ∑ t, C t • (A t).map φ = P.map φ * (∑ t, C t • (N t).map φ) * P'.map φ := by
  have hPP : P.map φ * P'.map φ = 1 := by
    rw [← Matrix.map_mul, matrix_map_eq_of_sub_mem_maximalIdeal φ hφ _ _ h1, Matrix.map_one φ (_root_.map_zero φ) (_root_.map_one φ)]
  have hA : ∀ t, (A t).map φ = P.map φ * (N t).map φ * P'.map φ := by
    intro t
    have h4 : (A t * P).map φ = (P * N t).map φ :=
      matrix_map_eq_of_sub_mem_maximalIdeal φ hφ _ _ fun i q => by
        have := h3 t i q
        rw [Matrix.sub_apply] at this
        rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 this
    calc (A t).map φ = (A t).map φ * (P.map φ * P'.map φ) := by rw [hPP, Matrix.mul_one]
      _ = (A t * P).map φ * P'.map φ := by rw [Matrix.map_mul, Matrix.mul_assoc]
      _ = P.map φ * (N t).map φ * P'.map φ := by rw [h4, Matrix.map_mul]
  simp only [hA]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

end Map

section Nil

variable {L : Type*} [CommRing L]

theorem matrix_pow_conj_succ {c : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix (Fin c) ι L)
    (P' : Matrix ι (Fin c) L) (h2 : P' * P = 1) (M : Matrix ι ι L) (k : ℕ) :
    (P * M * P') ^ (k + 1) = P * M ^ (k + 1) * P' := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ M]
    calc P * M ^ (k + 1) * P' * (P * M * P') = P * M ^ (k + 1) * (P' * P) * M * P' := by
          simp only [Matrix.mul_assoc]
      _ = P * (M ^ (k + 1) * M) * P' := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem isNilpotent_conj {c : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix (Fin c) ι L)
    (P' : Matrix ι (Fin c) L) (h2 : P' * P = 1) (M : Matrix ι ι L) (hM : IsNilpotent M) :
    IsNilpotent (P * M * P') := by
  obtain ⟨k, hk⟩ := hM
  refine ⟨k + 1, ?_⟩
  rw [matrix_pow_conj_succ P P' h2 M k, pow_succ, hk, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]

theorem isNilpotent_block_of_zero_top {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix (α ⊕ β) (α ⊕ β) L) (h0 : ∀ a x, M (Sum.inl a) x = 0)
    (hB : IsNilpotent (Matrix.of fun l l' : β => M (Sum.inr l) (Sum.inr l'))) : IsNilpotent M := by
  set B : Matrix β β L := Matrix.of fun l l' => M (Sum.inr l) (Sum.inr l')
  set Cm : Matrix β α L := Matrix.of fun l a => M (Sum.inr l) (Sum.inl a)
  have hM : M = Matrix.fromBlocks 0 0 Cm B := by
    ext (a | l) (a' | l')
    · simp [h0]
    · simp [h0]
    · simp [Cm]
    · simp [B]
  have hpow : ∀ k : ℕ, M ^ (k + 1) = Matrix.fromBlocks 0 0 (B ^ k * Cm) (B ^ (k + 1)) := by
    intro k
    induction k with
    | zero => simp [hM]
    | succ k ih =>
      rw [pow_succ, ih, hM, Matrix.fromBlocks_multiply]
      simp [pow_succ, Matrix.mul_assoc]
  obtain ⟨k, hk⟩ := hB
  refine ⟨k + 1, ?_⟩
  rw [hpow k, hk, pow_succ, hk]
  simp

end Nil

end Foliation.AllRanks.Local.LieAlgebroid
