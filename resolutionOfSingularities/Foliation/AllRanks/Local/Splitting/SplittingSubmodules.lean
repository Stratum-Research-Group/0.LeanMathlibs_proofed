import Foliation.AllRanks.Local.Splitting.SubmoduleSplittingFlatness
import Foliation.AllRanks.Local.Splitting.SylvesterOfCoprimeResidues

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

section IntSmall
variable {l m n : Type} [Fintype m]

theorem isIntegralMatrix_mul' {A : Matrix l m Ω} {B : Matrix m n Ω} (hA : IsIntegralMatrix A) (hB : IsIntegralMatrix B) : IsIntegralMatrix (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  classical
  induction (Finset.univ : Finset m) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ih)
    rw [norm_mul]; exact mul_le_one₀ (hA i x) (norm_nonneg _) (hB x j)

theorem isSmallMatrix_mul_isIntegralMatrix {A : Matrix l m Ω} {B : Matrix m n Ω} (hA : IsSmallMatrix A) (hB : IsIntegralMatrix B) : IsSmallMatrix (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine norm_sum_lt_one_of_forall_lt_one _ _ fun x _ => ?_
  rw [norm_mul]
  calc ‖A i x‖ * ‖B x j‖ ≤ ‖A i x‖ * 1 := mul_le_mul_of_nonneg_left (hB x j) (norm_nonneg _)
    _ < 1 := by rw [_root_.mul_one]; exact hA i x

theorem isIntegralMatrix_mul_isSmallMatrix {A : Matrix l m Ω} {B : Matrix m n Ω} (hA : IsIntegralMatrix A) (hB : IsSmallMatrix B) : IsSmallMatrix (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine norm_sum_lt_one_of_forall_lt_one _ _ fun x _ => ?_
  rw [norm_mul]
  calc ‖A i x‖ * ‖B x j‖ ≤ 1 * ‖B x j‖ := mul_le_mul_of_nonneg_right (hA i x) (norm_nonneg _)
    _ < 1 := by rw [_root_.one_mul]; exact hB x j

theorem isSmallMatrix_add {A B : Matrix l n Ω} (hA : IsSmallMatrix A) (hB : IsSmallMatrix B) : IsSmallMatrix (A + B) := fun i j =>
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hA i j) (hB i j))

theorem isSmallMatrix_sub {A B : Matrix l n Ω} (hA : IsSmallMatrix A) (hB : IsSmallMatrix B) : IsSmallMatrix (A - B) := by
  rw [sub_eq_add_neg]; exact isSmallMatrix_add hA fun i j => by rw [Matrix.neg_apply, norm_neg]; exact hB i j

theorem isIntegralMatrix_add {A B : Matrix l n Ω} (hA : IsIntegralMatrix A) (hB : IsIntegralMatrix B) : IsIntegralMatrix (A + B) := fun i j =>
  le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hA i j) (hB i j))

theorem isIntegralMatrix_of_isSmallMatrix {A : Matrix l n Ω} (hA : IsSmallMatrix A) : IsIntegralMatrix A := fun i j => (hA i j).le

theorem isSmallMatrix_smul_of_norm_le_one {A : Matrix l n Ω} (c : Ω) (hc : ‖c‖ ≤ 1) (hA : IsSmallMatrix A) : IsSmallMatrix (c • A) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  calc ‖c‖ * ‖A i j‖ ≤ 1 * ‖A i j‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ < 1 := by rw [_root_.one_mul]; exact hA i j

theorem isSmallMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix l n Ω) (h : ∀ i ∈ s, IsSmallMatrix (f i)) :
    IsSmallMatrix (∑ i ∈ s, f i) := fun a b => by
  rw [Matrix.sum_apply]; exact norm_sum_lt_one_of_forall_lt_one _ _ fun i hi => h i hi a b

theorem isIntegralMatrix_one [DecidableEq n] : IsIntegralMatrix (1 : Matrix n n Ω) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

end IntSmall

section Aeval
variable {n : Type} [Fintype n] [DecidableEq n]

theorem isIntegralMatrix_pow' {A : Matrix n n Ω} (hA : IsIntegralMatrix A) (i : ℕ) : IsIntegralMatrix (A ^ i) := by
  induction i with
  | zero => rw [pow_zero]; exact isIntegralMatrix_one
  | succ i ih => rw [pow_succ]; exact isIntegralMatrix_mul' ih hA

theorem isSmallMatrix_pow_sub' {X Y : Matrix n n Ω} (hX : IsIntegralMatrix X) (hY : IsIntegralMatrix Y) (hXY : IsSmallMatrix (X - Y)) (i : ℕ) :
    IsSmallMatrix (X ^ i - Y ^ i) := by
  induction i with
  | zero => simp only [pow_zero, sub_self]; intro a b; simp
  | succ i ih =>
    have e : X ^ (i + 1) - Y ^ (i + 1) = X * (X ^ i - Y ^ i) + (X - Y) * Y ^ i := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    exact isSmallMatrix_add (isIntegralMatrix_mul_isSmallMatrix hX ih) (isSmallMatrix_mul_isIntegralMatrix hXY (isIntegralMatrix_pow' hY i))

theorem isSmallMatrix_aeval_sub {X Y : Matrix n n Ω} (hX : IsIntegralMatrix X) (hY : IsIntegralMatrix Y) (hXY : IsSmallMatrix (X - Y))
    (p : Polynomial Ω) (hp : IsIntegralPoly p) : IsSmallMatrix (Polynomial.aeval X p - Polynomial.aeval Y p) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine isSmallMatrix_sum _ _ fun i _ => ?_
  rw [← smul_sub]
  exact isSmallMatrix_smul_of_norm_le_one _ (hp i) (isSmallMatrix_pow_sub' hX hY hXY i)

theorem isIntegralMatrix_aeval {X : Matrix n n Ω} (hX : IsIntegralMatrix X) (p : Polynomial Ω) (hp : IsIntegralPoly p) :
    IsIntegralMatrix (Polynomial.aeval X p) := by
  rw [Polynomial.aeval_eq_sum_range]
  intro a b
  rw [Matrix.sum_apply]
  classical
  induction (Finset.range (p.natDegree + 1)) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ih)
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_one₀ (hp x) (norm_nonneg _) (isIntegralMatrix_pow' hX x a b)

end Aeval

theorem aeval_conj {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (U : Matrix ι n Ω) (V : Matrix n ι Ω) (hUV : U * V = 1) (hVU : V * U = 1) (C : Matrix n n Ω)
    (p : Polynomial Ω) : Polynomial.aeval (U * C * V) p = U * Polynomial.aeval C p * V := by
  have hpow : ∀ i : ℕ, (U * C * V) ^ i = U * C ^ i * V := by
    intro i
    induction i with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hUV]
    | succ i ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V U, hVU, Matrix.one_mul]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpow, Matrix.mul_smul, Matrix.smul_mul]

theorem aeval_fromBlocks_diagonal {d₁ d₂ : ℕ} (A₁ : Matrix (Fin d₁) (Fin d₁) Ω) (A₂ : Matrix (Fin d₂) (Fin d₂) Ω)
    (p : Polynomial Ω) :
    Polynomial.aeval (Matrix.fromBlocks A₁ 0 0 A₂) p =
      Matrix.fromBlocks (Polynomial.aeval A₁ p) 0 0 (Polynomial.aeval A₂ p) := by
  have hpow : ∀ i : ℕ, (Matrix.fromBlocks A₁ 0 0 A₂) ^ i = Matrix.fromBlocks (A₁ ^ i) 0 0 (A₂ ^ i) := by
    intro i
    induction i with
    | zero => simp [Matrix.fromBlocks_one]
    | succ i ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp only [hpow]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> simp [Matrix.sum_apply, Matrix.fromBlocks]

theorem aeval_toBlocks_of_blockDiagonal {d₁ d₂ : ℕ} (A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω)
    (h12 : A.toBlocks₁₂ = 0) (h21 : A.toBlocks₂₁ = 0) (p : Polynomial Ω) :
    (Polynomial.aeval A p).toBlocks₁₁ = Polynomial.aeval A.toBlocks₁₁ p ∧
      (Polynomial.aeval A p).toBlocks₂₂ = Polynomial.aeval A.toBlocks₂₂ p := by
  have hA : A = Matrix.fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, h12, h21]
  constructor
  · conv_lhs => rw [hA, aeval_fromBlocks_diagonal, Matrix.toBlocks_fromBlocks₁₁]
  · conv_lhs => rw [hA, aeval_fromBlocks_diagonal, Matrix.toBlocks_fromBlocks₂₂]

section Assembly
variable {k : Type u} [Field k] [Algebra k Ω]

theorem span_eq_of_isLatticeInterBasis {n : ℕ} {P : Matrix (Fin n) (Fin n) Ω} {M' : Submodule Ω (Fin n → Ω)}
    {E : Matrix (Fin (Module.finrank Ω M')) (Fin n) Ω} (h : IsLatticeInterBasis P M' E) :
    Submodule.span Ω (Set.range E) = M' := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h.1 i
  · rw [finrank_span_eq_card h.2.1, Fintype.card_fin]

theorem vecMul_fromRows {d₁ d₂ n : ℕ} (E₁ : Matrix (Fin d₁) (Fin n) Ω) (E₂ : Matrix (Fin d₂) (Fin n) Ω)
    (c : Fin d₁ ⊕ Fin d₂ → Ω) :
    c ᵥ* Matrix.fromRows E₁ E₂ = (fun a => c (Sum.inl a)) ᵥ* E₁ + (fun b => c (Sum.inr b)) ᵥ* E₂ := by
  ext j; simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

theorem vecMul_mem_of_rows_mem {d n : ℕ} {M' : Submodule Ω (Fin n → Ω)} (E : Matrix (Fin d) (Fin n) Ω) (h : ∀ a, E a ∈ M')
    (c : Fin d → Ω) : c ᵥ* E ∈ M' := by
  rw [Matrix.vecMul_eq_sum]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h a)

theorem coeff_eq_zero_of_disjoint_rows {n d₁ d₂ : ℕ} {M₁ M₂ : Submodule Ω (Fin n → Ω)} (hc : Disjoint M₁ M₂)
    (E₁ : Matrix (Fin d₁) (Fin n) Ω) (E₂ : Matrix (Fin d₂) (Fin n) Ω) (h1 : ∀ a, E₁ a ∈ M₁)
    (h2 : ∀ b, E₂ b ∈ M₂) (hi2 : LinearIndependent Ω E₂) (c₁ : Fin d₁ → Ω) (c₂ : Fin d₂ → Ω)
    (hmem : c₁ ᵥ* E₁ + c₂ ᵥ* E₂ ∈ M₁) : c₂ = 0 := by
  have hm1 := vecMul_mem_of_rows_mem E₁ h1 c₁
  have hm2 := vecMul_mem_of_rows_mem E₂ h2 c₂
  have hm2' : c₂ ᵥ* E₂ ∈ M₁ := by have := Submodule.sub_mem _ hmem hm1; simpa using this
  have h0 : c₂ ᵥ* E₂ = 0 := (Submodule.disjoint_def.1 hc) _ hm2' hm2
  have hsum : ∑ b, c₂ b • E₂ b = 0 := by rw [← Matrix.vecMul_eq_sum]; exact h0
  funext b
  exact Fintype.linearIndependent_iff.1 hi2 _ hsum b

theorem exists_inv_adapted_rows {n d₁ d₂ : ℕ} {M₁ M₂ : Submodule Ω (Fin n → Ω)} (hc : Disjoint M₁ M₂)
    (E₁ : Matrix (Fin d₁) (Fin n) Ω) (E₂ : Matrix (Fin d₂) (Fin n) Ω) (h1 : ∀ a, E₁ a ∈ M₁)
    (h2 : ∀ b, E₂ b ∈ M₂) (hi1 : LinearIndependent Ω E₁) (hi2 : LinearIndependent Ω E₂) (hd : d₁ + d₂ = n) :
    ∃ Rinv : Matrix (Fin n) (Fin d₁ ⊕ Fin d₂) Ω,
      Rinv * Matrix.fromRows E₁ E₂ = 1 ∧ Matrix.fromRows E₁ E₂ * Rinv = 1 := by
  classical
  set R := Matrix.fromRows E₁ E₂ with hRdef
  have hR : (fun i => R i) = Sum.elim E₁ E₂ := by ext i; rcases i <;> rfl
  have hli : LinearIndependent Ω (fun i => R i) := by
    rw [hR]
    refine hi1.sum_type hi2 ?_
    refine hc.mono (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a, rfl⟩; exact h1 a
    · rintro _ ⟨b, rfl⟩; exact h2 b
  have htop : Submodule.span Ω (Set.range fun i => R i) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Module.finrank_fin_fun]; simp [hd]
  let b := Module.Basis.mk hli (by rw [htop])
  have hb : ∀ i, b i = R i := fun i => by simp [b]
  refine ⟨Matrix.of fun k i => b.repr (Pi.single k 1) i, ?_, ?_⟩
  · ext k l
    have h := congrFun (b.sum_repr (Pi.single k (1 : Ω))) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb] at h
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [h, Matrix.one_apply, Pi.single_apply]
    simp [eq_comm]
  · ext i j
    have hRi : R i = ∑ k, R i k • Pi.single k (1 : Ω) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    have h := congrArg (fun v => b.repr v j) hRi
    simp only [map_sum, _root_.map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [← h, ← hb i, Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]

theorem nablaVec_row_gaugeTransform (D : Derivation k Ω Ω) {ι : Type} [Fintype ι] {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω)
    (R : Matrix ι (Fin q) Ω) (Rinv : Matrix (Fin q) ι Ω) (hRR : Rinv * R = 1) (i : ι) :
    nablaVec D B (R i) = gaugeTransform D B R Rinv i ᵥ* R := by
  have e : (gaugeTransform D B R Rinv * R) i = (entrywiseDeriv D R + R * B) i := by rw [gaugeTransform_mul D B R Rinv hRR]
  ext j
  have := congrFun e j
  simp only [Matrix.mul_apply, Matrix.add_apply] at this
  simp only [nablaVec, Pi.add_apply, Matrix.vecMul, dotProduct, entrywiseDeriv]
  rw [this]; rfl

theorem offDiagBlocks_zero_of_stable (D : Derivation k Ω Ω) {n d₁ d₂ : ℕ} (B : Matrix (Fin n) (Fin n) Ω)
    {M₁ M₂ : Submodule Ω (Fin n → Ω)} (hc : Disjoint M₁ M₂)
    (E₁ : Matrix (Fin d₁) (Fin n) Ω) (E₂ : Matrix (Fin d₂) (Fin n) Ω) (h1 : ∀ a, E₁ a ∈ M₁)
    (h2 : ∀ b, E₂ b ∈ M₂) (hi1 : LinearIndependent Ω E₁) (hi2 : LinearIndependent Ω E₂)
    (Rinv : Matrix (Fin n) (Fin d₁ ⊕ Fin d₂) Ω) (hRR : Rinv * Matrix.fromRows E₁ E₂ = 1)
    (hs1 : IsNablaStable D B M₁) (hs2 : IsNablaStable D B M₂) :
    (gaugeTransform D B (Matrix.fromRows E₁ E₂) Rinv).toBlocks₁₂ = 0 ∧ (gaugeTransform D B (Matrix.fromRows E₁ E₂) Rinv).toBlocks₂₁ = 0 := by
  set G := gaugeTransform D B (Matrix.fromRows E₁ E₂) Rinv
  constructor
  · ext a b
    have hrow := nablaVec_row_gaugeTransform D B _ Rinv hRR (Sum.inl a)
    have hm : nablaVec D B (E₁ a) ∈ M₁ := hs1 _ (h1 a)
    change nablaVec D B (E₁ a) = _ at hrow
    rw [hrow, vecMul_fromRows] at hm
    have := coeff_eq_zero_of_disjoint_rows hc E₁ E₂ h1 h2 hi2 _ _ hm
    exact congrFun this b
  · ext b a
    have hrow := nablaVec_row_gaugeTransform D B _ Rinv hRR (Sum.inr b)
    have hm : nablaVec D B (E₂ b) ∈ M₂ := hs2 _ (h2 b)
    change nablaVec D B (E₂ b) = _ at hrow
    rw [hrow, vecMul_fromRows, add_comm] at hm
    have := coeff_eq_zero_of_disjoint_rows hc.symm E₂ E₁ h2 h1 hi1 _ _ hm
    exact congrFun this a

theorem nablaVec_add (D : Derivation k Ω Ω) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) (v w : Fin q → Ω) :
    nablaVec D B (v + w) = nablaVec D B v + nablaVec D B w := by
  ext j; simp [nablaVec, Matrix.add_vecMul]; ring

theorem nablaVec_smul (D : Derivation k Ω Ω) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) (c : Ω) (v : Fin q → Ω) :
    nablaVec D B (c • v) = D c • v + c • nablaVec D B v := by
  ext j; simp [nablaVec, Derivation.leibniz, Matrix.smul_vecMul]; ring

theorem stable_left_of_blocks (D : Derivation k Ω Ω) {n d₁ d₂ : ℕ} (B : Matrix (Fin n) (Fin n) Ω)
    {M₁ : Submodule Ω (Fin n → Ω)} (E₁ : Matrix (Fin d₁) (Fin n) Ω) (E₂ : Matrix (Fin d₂) (Fin n) Ω)
    (hspan : Submodule.span Ω (Set.range E₁) = M₁) (h1 : ∀ a, E₁ a ∈ M₁)
    (Rinv : Matrix (Fin n) (Fin d₁ ⊕ Fin d₂) Ω) (hRR : Rinv * Matrix.fromRows E₁ E₂ = 1)
    (h12 : (gaugeTransform D B (Matrix.fromRows E₁ E₂) Rinv).toBlocks₁₂ = 0) : IsNablaStable D B M₁ := by
  intro v hv
  rw [← hspan] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have hrow := nablaVec_row_gaugeTransform D B _ Rinv hRR (Sum.inl a)
    change nablaVec D B (E₁ a) = _ at hrow
    rw [hrow, vecMul_fromRows]
    have : (fun b => gaugeTransform D B (Matrix.fromRows E₁ E₂) Rinv (Sum.inl a) (Sum.inr b)) = 0 := by
      funext b; exact congrFun (congrFun h12 a) b
    rw [this, Matrix.zero_vecMul, add_zero]
    exact vecMul_mem_of_rows_mem E₁ h1 _
  | zero => have : nablaVec D B 0 = 0 := by ext j; simp [nablaVec]
            rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [nablaVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x hxm hx =>
    rw [nablaVec_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hx)
    rw [← hspan]; exact hxm

theorem stable_right_of_blocks (D : Derivation k Ω Ω) {n d₁ d₂ : ℕ} (B : Matrix (Fin n) (Fin n) Ω)
    {M₂ : Submodule Ω (Fin n → Ω)} (E₁ : Matrix (Fin d₁) (Fin n) Ω) (E₂ : Matrix (Fin d₂) (Fin n) Ω)
    (hspan : Submodule.span Ω (Set.range E₂) = M₂) (h2 : ∀ b, E₂ b ∈ M₂)
    (Rinv : Matrix (Fin n) (Fin d₁ ⊕ Fin d₂) Ω) (hRR : Rinv * Matrix.fromRows E₁ E₂ = 1)
    (h21 : (gaugeTransform D B (Matrix.fromRows E₁ E₂) Rinv).toBlocks₂₁ = 0) : IsNablaStable D B M₂ := by
  intro v hv
  rw [← hspan] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    have hrow := nablaVec_row_gaugeTransform D B _ Rinv hRR (Sum.inr b)
    change nablaVec D B (E₂ b) = _ at hrow
    rw [hrow, vecMul_fromRows]
    have : (fun a => gaugeTransform D B (Matrix.fromRows E₁ E₂) Rinv (Sum.inr b) (Sum.inl a)) = 0 := by
      funext a; exact congrFun (congrFun h21 b) a
    rw [this, Matrix.zero_vecMul, zero_add]
    exact vecMul_mem_of_rows_mem E₂ h2 _
  | zero => have : nablaVec D B 0 = 0 := by ext j; simp [nablaVec]
            rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [nablaVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x hxm hx =>
    rw [nablaVec_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hx)
    rw [← hspan]; exact hxm

end Assembly

section Assembly2
variable {k : Type u} [Field k] [Algebra k Ω]

theorem isInMaximalIdealVector_vecMul_isIntegralMatrix {m n : Type} [Fintype m] {r : m → Ω} {V : Matrix m n Ω} (hr : IsInMaximalIdealVector r) (hV : IsIntegralMatrix V) :
    IsInMaximalIdealVector (r ᵥ* V) := fun j => by
  simp only [Matrix.vecMul, dotProduct]
  refine norm_sum_lt_one_of_forall_lt_one _ _ fun x _ => ?_
  rw [norm_mul]
  calc ‖r x‖ * ‖V x j‖ ≤ ‖r x‖ * 1 := mul_le_mul_of_nonneg_left (hV x j) (norm_nonneg _)
    _ < 1 := by rw [_root_.mul_one]; exact hr x

theorem norm_scaled_derivation_lt_one {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {D : Derivation k Ω Ω} {s : ℝ}
    (hlev : IsAdmissibleLevel F D s) {u : Ω} (hu : ‖u‖ ≤ 1) : ‖F.valuePow (-s) * D u‖ < 1 := by
  have hx : ‖F.valuePow (-s)‖ = Real.exp s := by
    rw [Curves.Local.Derivations.norm_xpow_eq_exp_neg hStd.2 (Submodule.neg_mem _ hlev.2.1), neg_neg]
  by_cases h0 : u = 0
  · rw [h0, _root_.map_zero, MulZeroClass.mul_zero, norm_zero]; exact one_pos
  · have h := nu_apply_gt_of_isAdmissibleLevel hStd hlev u h0
    rw [nu_eq_addValReal h0, ← EReal.coe_add] at h
    have h2 := norm_lt_of_lt_nu h
    rw [norm_mul, hx]
    have hp : 0 < ‖u‖ := norm_pos_iff.2 h0
    have e : Real.exp (-(s + addValReal u)) = Real.exp (-s) * ‖u‖ := by
      rw [addValReal, neg_add, neg_neg, Real.exp_add, Real.exp_log hp]
    rw [e] at h2
    calc Real.exp s * ‖D u‖ < Real.exp s * (Real.exp (-s) * ‖u‖) := mul_lt_mul_of_pos_left h2 (Real.exp_pos s)
      _ = ‖u‖ := by rw [← _root_.mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, _root_.one_mul]
      _ ≤ 1 := hu

theorem isIntegralMatrix_sylv_adaptedBasis {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {D : Derivation k Ω Ω} {s : ℝ}
    (hlev : IsAdmissibleLevel F D s) {n d₁ d₂ : ℕ} (B P : Matrix (Fin n) (Fin n) Ω) (hP : IsUnit P.det)
    (hInt : IsIntegralMatrix (F.valuePow (-s) • Statement.gaugeTransform D B P)) (R : Matrix (Fin d₁ ⊕ Fin d₂) (Fin n) Ω)
    (Rinv : Matrix (Fin n) (Fin d₁ ⊕ Fin d₂) Ω) (hRR : Rinv * R = 1) (hRR' : R * Rinv = 1)
    (hRlat : ∀ i, MemRowLattice P (R i)) (hPR : ∀ k, IsIntegralVector (P k ᵥ* Rinv))
    (h12 : (gaugeTransform D B R Rinv).toBlocks₁₂ = 0) (h21 : (gaugeTransform D B R Rinv).toBlocks₂₁ = 0)
    (P₁ P₂ : Polynomial Ω) (hip1 : IsIntegralPoly P₁) (hip2 : IsIntegralPoly P₂) (hcop : IsCoprimeResidue P₁ P₂)
    (hres1 : ∀ a, IsInMaximalIdealVector ((R (Sum.inl a) ᵥ* P⁻¹) ᵥ* Polynomial.aeval (F.valuePow (-s) • Statement.gaugeTransform D B P) P₁))
    (hres2 : ∀ b, IsInMaximalIdealVector ((R (Sum.inr b) ᵥ* P⁻¹) ᵥ* Polynomial.aeval (F.valuePow (-s) • Statement.gaugeTransform D B P) P₂)) :
    IsIntegralMatrix (F.valuePow (-s) • gaugeTransform D B R Rinv) ∧
      ResidualSylvesterInjective (F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₁₁) (F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₂₂) ∧
      ResidualSylvesterInjective (F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₂₂) (F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₁₁) := by
  classical
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix (Fin d₁ ⊕ Fin d₂) (Fin n) Ω, U = R * P⁻¹ := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : Matrix (Fin n) (Fin d₁ ⊕ Fin d₂) Ω, V = P * Rinv := ⟨_, rfl⟩
  have hPi : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hPi' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hUV : U * V = 1 := by
    rw [hUdef, hVdef, Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹, hPi, Matrix.one_mul, hRR']
  have hVU : V * U = 1 := by
    rw [hUdef, hVdef, Matrix.mul_assoc, ← Matrix.mul_assoc Rinv, hRR, Matrix.one_mul, hPi']
  have hR : R = U * P := by rw [hUdef, Matrix.mul_assoc, hPi, Matrix.mul_one]
  have hRinv : Rinv = P⁻¹ * V := by rw [hVdef, ← Matrix.mul_assoc, hPi, Matrix.one_mul]
  have hG : gaugeTransform D B R Rinv = (entrywiseDeriv D U + U * Statement.gaugeTransform D B P) * V := by
    unfold gaugeTransform Statement.gaugeTransform
    rw [hR, hRinv, entrywiseDeriv_mul_rect]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P⁻¹ V, hPi', Matrix.one_mul]
    abel
  have hUi : IsIntegralMatrix U := fun i j => by
    have := hRlat i j
    rw [hUdef]; simpa [MemRowLattice, Matrix.vecMul, Matrix.mul_apply, dotProduct] using this
  have hVi : IsIntegralMatrix V := fun k i => by
    have := hPR k i
    rw [hVdef]; simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct] using this
  set Ap := F.valuePow (-s) • Statement.gaugeTransform D B P with hAp
  have hS : IsSmallMatrix ((F.valuePow (-s) • entrywiseDeriv D U) * V) :=
    isSmallMatrix_mul_isIntegralMatrix (fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul]; exact norm_scaled_derivation_lt_one hStd hlev (hUi i j)) hVi
  have hC : IsIntegralMatrix (U * Ap * V) := isIntegralMatrix_mul' (isIntegralMatrix_mul' hUi hInt) hVi
  have hAR : F.valuePow (-s) • gaugeTransform D B R Rinv = (F.valuePow (-s) • entrywiseDeriv D U) * V + U * Ap * V := by
    rw [hG, hAp, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.add_mul]
  have hARi : IsIntegralMatrix (F.valuePow (-s) • gaugeTransform D B R Rinv) := by
    rw [hAR]; exact isIntegralMatrix_add (isIntegralMatrix_of_isSmallMatrix hS) hC
  have hdiff : IsSmallMatrix (F.valuePow (-s) • gaugeTransform D B R Rinv - U * Ap * V) := by
    rw [hAR, add_sub_cancel_right]; exact hS
  have hb12 : (F.valuePow (-s) • gaugeTransform D B R Rinv).toBlocks₁₂ = 0 := by
    ext a b; have := congrFun (congrFun h12 a) b
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
    rw [this, MulZeroClass.mul_zero]
  have hb21 : (F.valuePow (-s) • gaugeTransform D B R Rinv).toBlocks₂₁ = 0 := by
    ext a b; have := congrFun (congrFun h21 a) b
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
    rw [this, MulZeroClass.mul_zero]
  have e11 : (F.valuePow (-s) • gaugeTransform D B R Rinv).toBlocks₁₁ = F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₁₁ := by
    ext a b; rfl
  have e22 : (F.valuePow (-s) • gaugeTransform D B R Rinv).toBlocks₂₂ = F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₂₂ := by
    ext a b; rfl

  have hsm : ∀ (p : Polynomial Ω), IsIntegralPoly p → ∀ (sel : (Fin d₁ ⊕ Fin d₂) → Prop),
      (∀ i, sel i → IsInMaximalIdealVector ((R i ᵥ* P⁻¹) ᵥ* Polynomial.aeval Ap p)) →
      ∀ i j, sel i → ‖Polynomial.aeval (F.valuePow (-s) • gaugeTransform D B R Rinv) p i j‖ < 1 := by
    intro p hp sel hsel i j hi
    have h1 := isSmallMatrix_aeval_sub hARi hC hdiff p hp i j
    have h2 : Polynomial.aeval (U * Ap * V) p = U * Polynomial.aeval Ap p * V := aeval_conj U V hUV hVU Ap p
    have hrow : (U * Polynomial.aeval Ap p * V) i j = ((R i ᵥ* P⁻¹) ᵥ* Polynomial.aeval Ap p ᵥ* V) j := by
      rw [hUdef]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.sum_mul, _root_.mul_assoc]
    have h3 : ‖(U * Polynomial.aeval Ap p * V) i j‖ < 1 := by
      rw [hrow]; exact isInMaximalIdealVector_vecMul_isIntegralMatrix (hsel i hi) hVi j
    rw [h2] at h1
    have := IsUltrametricDist.norm_add_le_max (Polynomial.aeval (F.valuePow (-s) • gaugeTransform D B R Rinv) p i j -
      (U * Polynomial.aeval Ap p * V) i j) ((U * Polynomial.aeval Ap p * V) i j)
    rw [sub_add_cancel] at this
    exact lt_of_le_of_lt this (max_lt (by simpa using h1) h3)
  obtain ⟨hblk1, hblk2⟩ := aeval_toBlocks_of_blockDiagonal _ hb12 hb21 P₁
  obtain ⟨hblk1', hblk2'⟩ := aeval_toBlocks_of_blockDiagonal _ hb12 hb21 P₂
  have hs1 : IsSmallMatrix (Polynomial.aeval (F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₁₁) P₁) := by
    rw [← e11, ← hblk1]
    intro a b
    exact hsm P₁ hip1 (fun i => ∃ a, i = Sum.inl a) (by rintro _ ⟨a, rfl⟩; exact hres1 a) _ _ ⟨a, rfl⟩
  have hs2 : IsSmallMatrix (Polynomial.aeval (F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₂₂) P₂) := by
    rw [← e22, ← hblk2']
    intro a b
    exact hsm P₂ hip2 (fun i => ∃ b, i = Sum.inr b) (by rintro _ ⟨b, rfl⟩; exact hres2 b) _ _ ⟨a, rfl⟩
  have hi11 : IsIntegralMatrix (F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₁₁) := by
    rw [← e11]; intro a b; exact hARi _ _
  have hi22 : IsIntegralMatrix (F.valuePow (-s) • (gaugeTransform D B R Rinv).toBlocks₂₂) := by
    rw [← e22]; intro a b; exact hARi _ _
  exact ⟨hARi, sylv_of_isCoprimeResidue hi11 hi22 P₁ P₂ hip2 hcop hs1 hs2,
    sylv_of_isCoprimeResidue' hi11 hi22 P₁ P₂ hip1 hcop hs1 hs2⟩

end Assembly2

section Main
variable {k : Type u} [Field k] [Algebra k Ω]

theorem toBlocks₂₁_gaugeCommutator (D : Derivation k Ω Ω) {d₁ d₂ : ℕ} (Q G : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω)
    (hG12 : G.toBlocks₁₂ = 0) (hG21 : G.toBlocks₂₁ = 0) :
    (entrywiseDeriv D Q + Q * G - G * Q).toBlocks₂₁ =
      entrywiseDeriv D Q.toBlocks₂₁ + Q.toBlocks₂₁ * G.toBlocks₁₁ - G.toBlocks₂₂ * Q.toBlocks₂₁ := by
  have z12 : ∀ a b, G (Sum.inl a) (Sum.inr b) = 0 := fun a b => congrFun (congrFun hG12 a) b
  have z21 : ∀ a b, G (Sum.inr a) (Sum.inl b) = 0 := fun a b => congrFun (congrFun hG21 a) b
  ext a b
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, entrywiseDeriv,
    z12, z21]

theorem toBlocks₁₂_gaugeCommutator (D : Derivation k Ω Ω) {d₁ d₂ : ℕ} (Q G : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω)
    (hG12 : G.toBlocks₁₂ = 0) (hG21 : G.toBlocks₂₁ = 0) :
    (entrywiseDeriv D Q + Q * G - G * Q).toBlocks₁₂ =
      entrywiseDeriv D Q.toBlocks₁₂ + Q.toBlocks₁₂ * G.toBlocks₂₂ - G.toBlocks₁₁ * Q.toBlocks₁₂ := by
  have z12 : ∀ a b, G (Sum.inl a) (Sum.inr b) = 0 := fun a b => congrFun (congrFun hG12 a) b
  have z21 : ∀ a b, G (Sum.inr a) (Sum.inl b) = 0 := fun a b => congrFun (congrFun hG21 a) b
  ext a b
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, entrywiseDeriv,
    z12, z21]

theorem residueSplittingSubmodules_of_latticeSummand (K : IntermediateField k Ω) (F : MonomialFrame K) (h6 : LatticeInterSubspaceSummand Ω) (h11 : AdjointActionSmallBasis K F) :
    ResidueSplittingSubmodules K F := by
  intro hStd A hA N₂ hF2 hNo M hFM X s hlev P P₁ P₂ hP hInt _ _ hip1 hip2 _ _ hcop _ M₁ M₂ hsplit Y
  classical
  obtain ⟨hcompl, hs1, hs2, hlat, hres⟩ := hsplit
  obtain ⟨E₁, hLB1, -, -⟩ := h6 inferInstance M.rank P hP M₁
  obtain ⟨E₂, hLB2, -, -⟩ := h6 inferInstance M.rank P hP M₂
  have hd : Module.finrank Ω M₁ + Module.finrank Ω M₂ = M.rank := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
  obtain ⟨Rinv, hRR, hRR'⟩ := exists_inv_adapted_rows hcompl.1 E₁ E₂ hLB1.1 hLB2.1 hLB1.2.1 hLB2.2.1 hd
  have hRlat : ∀ i, MemRowLattice P (Matrix.fromRows E₁ E₂ i) := by
    rintro (a | b)
    · exact hLB1.2.2.1 a
    · exact hLB2.2.2.1 b
  have hPR : ∀ kk, IsIntegralVector (P kk ᵥ* Rinv) := by
    intro kk
    have hin : MemRowLattice P (P kk) := by
      have e : P kk ᵥ* P⁻¹ = (P * P⁻¹) kk := by ext; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
      intro j
      rw [e, Matrix.mul_nonsing_inv P hP, Matrix.one_apply]; split_ifs <;> simp
    obtain ⟨w₁, hw₁, w₂, hw₂, hl1, hl2, hsum⟩ := hlat _ hin
    obtain ⟨c₁, hc₁, rfl⟩ := hLB1.2.2.2 w₁ hw₁ hl1
    obtain ⟨c₂, hc₂, rfl⟩ := hLB2.2.2.2 w₂ hw₂ hl2
    have e : P kk = Sum.elim c₁ c₂ ᵥ* Matrix.fromRows E₁ E₂ := by
      rw [vecMul_fromRows]; exact hsum
    rw [e, Matrix.vecMul_vecMul, hRR', Matrix.vecMul_one]
    rintro (a | b)
    · exact hc₁ a
    · exact hc₂ b
  obtain ⟨hX12, hX21⟩ := offDiagBlocks_zero_of_stable (A.anchor X) (M.connMatrixAt X) hcompl.1 E₁ E₂ hLB1.1 hLB2.1 hLB1.2.1
    hLB2.2.1 Rinv hRR hs1 hs2
  have hres1 := (hres M₁ P₁ (Or.inl ⟨rfl, rfl⟩)).1
  have hres2 := (hres M₂ P₂ (Or.inr ⟨rfl, rfl⟩)).1
  obtain ⟨hARi, hSy12, hSy21⟩ := isIntegralMatrix_sylv_adaptedBasis hStd hlev (M.connMatrixAt X) P hP hInt (Matrix.fromRows E₁ E₂) Rinv hRR hRR'
    hRlat hPR hX12 hX21 P₁ P₂ hip1 hip2 hcop (fun a => hres1 _ (hLB1.1 a) (hLB1.2.2.1 a))
    (fun b => hres2 _ (hLB2.1 b) (hLB2.2.2.1 b))
  obtain ⟨Ym, cc, hYu, hbrk, hcc⟩ := h11 hStd A hA N₂ hF2 hNo X s hlev
  set R := Matrix.fromRows E₁ E₂ with hRdef
  set GZ : (Fin A.ρ → Ω) → Matrix (Fin (Module.finrank Ω M₁) ⊕ Fin (Module.finrank Ω M₂))
    (Fin (Module.finrank Ω M₁) ⊕ Fin (Module.finrank Ω M₂)) Ω := fun Z => gaugeTransform (A.anchor Z) (M.connMatrixAt Z) R Rinv with hGZ
  set J : Matrix (Fin (Module.finrank Ω M₁) ⊕ Fin (Module.finrank Ω M₂))
    (Fin (Module.finrank Ω M₁) ⊕ Fin (Module.finrank Ω M₂)) Ω := Matrix.diagonal (Sum.elim 1 0) with hJdef
  set QZ := fun Z => J * GZ Z - GZ Z * J with hQZ
  have hJ : ∀ D : Derivation k Ω Ω, entrywiseDeriv D J = 0 := by
    intro D; ext i j
    simp only [entrywiseDeriv, hJdef, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs
    · rcases i with a | a <;> simp
    · simp
  have hQe : ∀ Z i j, QZ Z i j = (Sum.elim (1 : Fin (Module.finrank Ω M₁) → Ω) 0 i -
      Sum.elim (1 : Fin (Module.finrank Ω M₁) → Ω) 0 j) * GZ Z i j := by
    intro Z i j
    simp only [hQZ, hJdef, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  have hJcomm : J * GZ X = GZ X * J := by
    rw [← sub_eq_zero]; ext i j
    have := hQe X i j
    simp only [hQZ] at this
    rw [Matrix.zero_apply, this]
    rcases i with a | a <;> rcases j with b | b
    · simp
    · simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.zero_apply, sub_zero, _root_.one_mul]
      exact congrFun (congrFun hX12 a) b
    · simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.zero_apply, zero_sub, _root_.neg_mul, _root_.one_mul, neg_eq_zero]
      exact congrFun (congrFun hX21 a) b
    · simp
  have hQlin : ∀ (c : Fin A.ρ → Ω), QZ (∑ l, c l • Ym l) = ∑ l, c l • QZ (Ym l) := by
    intro c
    have e := gaugeTransform_sum_smul M R Rinv c (fun l => Ym l)
    simp only [hQZ, hGZ]
    erw [e]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_sub_distrib, ← smul_sub]
  have had : ∀ j, entrywiseDeriv (A.anchor X) (QZ (Ym j)) + QZ (Ym j) * GZ X - GZ X * QZ (Ym j) =
      ∑ l, cc j l • QZ (Ym l) := by
    intro j
    rw [← hQlin, ← hbrk j]
    exact commutator_projector_flat _ _ J _ _ _ (hJ _) (hJ _) hJcomm
      (curvature_gaugeTransform _ _ _ _ _ _ R Rinv hRR hRR' (hat_brk_commutator hA X (Ym j)) (flat_connMatrixAt_commutator hFM X (Ym j)))
  have hsum21 : ∀ (c : Fin A.ρ → Ω) (Q : Fin A.ρ → Matrix (Fin (Module.finrank Ω M₁) ⊕ Fin (Module.finrank Ω M₂))
      (Fin (Module.finrank Ω M₁) ⊕ Fin (Module.finrank Ω M₂)) Ω),
      (∑ l, c l • Q l).toBlocks₂₁ = ∑ l, c l • (Q l).toBlocks₂₁ := by
    intro c Q; ext a b; simp [Matrix.toBlocks₂₁, Matrix.sum_apply]
  have hsum12 : ∀ (c : Fin A.ρ → Ω) (Q : Fin A.ρ → Matrix (Fin (Module.finrank Ω M₁) ⊕ Fin (Module.finrank Ω M₂))
      (Fin (Module.finrank Ω M₁) ⊕ Fin (Module.finrank Ω M₂)) Ω),
      (∑ l, c l • Q l).toBlocks₁₂ = ∑ l, c l • (Q l).toBlocks₁₂ := by
    intro c Q; ext a b; simp [Matrix.toBlocks₁₂, Matrix.sum_apply]
  have hvan := offDiagBlocks_eq_zero_of_valuation hStd (A.anchor X) s hlev (GZ X).toBlocks₁₁ (GZ X).toBlocks₂₂
    (fun a b => hARi _ _) (fun a b => hARi _ _) hSy12 hSy21
    (fun j => (QZ (Ym j)).toBlocks₁₂) (fun j => (QZ (Ym j)).toBlocks₂₁) cc (fun j l => hcc j l)
    (fun j => by rw [← toBlocks₂₁_gaugeCommutator _ _ _ hX12 hX21, had j, hsum21])
    (fun j => by rw [← toBlocks₁₂_gaugeCommutator _ _ _ hX12 hX21, had j, hsum12])
  have hQ0 : ∀ j, QZ (Ym j) = 0 := by
    intro j
    obtain ⟨h1, h2⟩ := hvan j
    ext i i'
    rw [hQe, Matrix.zero_apply]
    rcases i with a | a <;> rcases i' with b | b
    · simp
    · have := congrFun (congrFun h1 a) b
      simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply] at this
      have e := hQe (Ym j) (Sum.inl a) (Sum.inr b)
      rw [this] at e; exact e.symm
    · have := congrFun (congrFun h2 a) b
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this
      have e := hQe (Ym j) (Sum.inr a) (Sum.inl b)
      rw [this] at e; exact e.symm
    · simp
  have hYdec : Y = ∑ l, (Y ᵥ* Ym⁻¹) l • Ym l := by
    rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul Ym hYu, Matrix.vecMul_one]
  have hQY : QZ Y = 0 := by
    rw [hYdec, hQlin]; simp [hQ0]
  have hY12 : (GZ Y).toBlocks₁₂ = 0 := by
    ext a b
    have := hQe Y (Sum.inl a) (Sum.inr b)
    rw [hQY, Matrix.zero_apply] at this
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.zero_apply, sub_zero, _root_.one_mul] at this
    exact this.symm
  have hY21 : (GZ Y).toBlocks₂₁ = 0 := by
    ext a b
    have := hQe Y (Sum.inr a) (Sum.inl b)
    rw [hQY, Matrix.zero_apply] at this
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.zero_apply, zero_sub, _root_.neg_mul, _root_.one_mul] at this
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply]
    exact neg_eq_zero.1 this.symm
  exact ⟨stable_left_of_blocks _ _ E₁ E₂ (span_eq_of_isLatticeInterBasis hLB1) hLB1.1 Rinv hRR hY12,
    stable_right_of_blocks _ _ E₁ E₂ (span_eq_of_isLatticeInterBasis hLB2) hLB2.1 Rinv hRR hY21⟩

end Main

end Foliation.AllRanks.Local.Splitting
