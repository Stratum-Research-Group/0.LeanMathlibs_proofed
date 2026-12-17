import Foliation.AllRanks.Local.TerminalCase.BridgeToTerminalData
import Foliation.AllRanks.Local.TerminalCase.GaugeChangeOfModuleBasis
import Foliation.AllRanks.Local.TerminalCase.StableLatticesForFrame

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition DenseTowers SplittingOperator Splitting Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem gauge_gauge_eq_gauge_mul {n : Type} [Fintype n] [DecidableEq n] (D : Derivation k Ω Ω) (B P Q : Matrix n n Ω)
    (hP : IsUnit P.det) : Statement.gaugeTransform D (Statement.gaugeTransform D B P) Q = Statement.gaugeTransform D B (Q * P) := by
  have h2 : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  have e : P * (P⁻¹ * Q⁻¹) = Q⁻¹ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  unfold Statement.gaugeTransform
  rw [entrywiseDeriv_mul_leibniz, Matrix.mul_inv_rev]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, e]
  abel

theorem gauge_zero_zero {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n Ω) :
    Statement.gaugeTransform (0 : Derivation k Ω Ω) 0 P = 0 := by
  have h00 : Statement.entrywiseDeriv (0 : Derivation k Ω Ω) P = 0 := by ext i i'; simp [Statement.entrywiseDeriv]
  rw [Statement.gaugeTransform, h00]; simp

theorem nonsingular_inv_isGraded {q : ℕ} {Ξ : Type} [DecidableEq Ξ] (d₁ d₂ : Fin q → Ξ) (M : Matrix (Fin q) (Fin q) Ω)
    (hM : IsUnit M.det) (hg : ∀ i l, M i l ≠ 0 → d₁ l = d₂ i) : ∀ l i, M⁻¹ l i ≠ 0 → d₂ i = d₁ l := by
  intro l i hli
  by_contra hne
  set χ := d₂ i
  set Pi1 : Matrix (Fin q) (Fin q) Ω := Matrix.diagonal (fun b => if d₁ b = χ then 1 else 0)
  set Pi2 : Matrix (Fin q) (Fin q) Ω := Matrix.diagonal (fun a => if d₂ a = χ then 1 else 0)
  have hcomm : Pi2 * M = M * Pi1 := by
    ext a b
    simp only [Pi1, Pi2, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hab : M a b = 0
    · simp [hab]
    · rw [hg a b hab, mul_comm]
  have h1 : M * M⁻¹ = 1 := mul_nonsing_inv M hM
  have h2 : M⁻¹ * M = 1 := nonsing_inv_mul M hM
  have hcomm' : M⁻¹ * Pi2 = Pi1 * M⁻¹ := by
    calc M⁻¹ * Pi2 = M⁻¹ * Pi2 * (M * M⁻¹) := by rw [h1, Matrix.mul_one]
      _ = M⁻¹ * (Pi2 * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (M * Pi1) * M⁻¹ := by rw [hcomm]
      _ = Pi1 * M⁻¹ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have := congrFun (congrFun hcomm' l) i
  simp only [Pi1, Pi2, Matrix.diagonal_mul, Matrix.mul_diagonal] at this
  rw [if_pos rfl, _root_.mul_one, if_neg (Ne.symm hne), MulZeroClass.zero_mul] at this
  exact hli this

theorem gauge_homogeneous_of_homogeneous_basis {q : ℕ} {Ξ : Type} [AddCommGroup Ξ] [DecidableEq Ξ] (D : Derivation k Ω Ω) (δ : Ξ)
    (hD : δ ≠ 0 → D = 0) (d₀ d : Fin q → Ξ) (B Q : Matrix (Fin q) (Fin q) Ω) (hQ : IsUnit Q.det)
    (hB : ∀ l l', B l l' ≠ 0 → d₀ l' = d₀ l + δ) (hQg : ∀ i l, Q i l ≠ 0 → d₀ l = d i) :
    ∀ l l', Statement.gaugeTransform D B Q l l' ≠ 0 → d l' = d l + δ := by
  intro l l' hne
  have hinv := nonsingular_inv_isGraded d₀ d Q hQ hQg
  rw [Statement.gaugeTransform, Matrix.mul_apply] at hne
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hm1 : (Statement.entrywiseDeriv D Q + Q * B) l m ≠ 0 := left_ne_zero_of_mul hm
  have hm2 : Q⁻¹ m l' ≠ 0 := right_ne_zero_of_mul hm
  have hdl' : d l' = d₀ m := hinv m l' hm2
  rw [Matrix.add_apply, Matrix.mul_apply] at hm1
  by_cases hDQ : Statement.entrywiseDeriv D Q l m = 0
  · rw [hDQ, zero_add] at hm1
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm1
    have hQa : d₀ a = d l := hQg l a (left_ne_zero_of_mul ha)
    have hBa : d₀ m = d₀ a + δ := hB a m (right_ne_zero_of_mul ha)
    rw [hdl', hBa, hQa]
  · have hD0 : D ≠ 0 := fun h => hDQ (by simp [Statement.entrywiseDeriv, h])
    have hδ : δ = 0 := by by_contra h; exact hD0 (hD h)
    have hQlm : Q l m ≠ 0 := fun h => hDQ (by simp [Statement.entrywiseDeriv, h])
    rw [hdl', hδ, add_zero]
    exact hQg l m hQlm

theorem det_mem_subfield (L : Subfield Ω) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n Ω) (h : ∀ i j, M i j ∈ L) :
    M.det ∈ L := by
  rw [Matrix.det_apply]
  refine L.sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact L.zsmul_mem (L.prod_mem fun i _ => h _ _) _

theorem inv_apply_mem_subfield (L : Subfield Ω) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n Ω) (h : ∀ i j, M i j ∈ L) :
    ∀ i j, M⁻¹ i j ∈ L := by
  intro i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine L.mul_mem (L.inv_mem (det_mem_subfield L M h)) ?_
  rw [Matrix.adjugate_apply]
  refine det_mem_subfield L _ fun a b => ?_
  by_cases hab : a = j
  · subst hab; rw [Matrix.updateRow_self]; by_cases hb : b = i
    · subst hb; simp [L.one_mem]
    · simp [hb, L.zero_mem]
  · rw [Matrix.updateRow_ne hab]; exact h _ _

theorem gauge_mem_completionIn_of_rational_basis {K : IntermediateField k Ω} {n : Type} [Fintype n] [DecidableEq n] (D : Derivation k Ω Ω)
    (hD : ∀ w ∈ K, D w ∈ K) (B Q : Matrix n n Ω) (hB : ∀ i j, B i j ∈ completionIn K) (hQ : ∀ i j, Q i j ∈ K) :
    ∀ i j, Statement.gaugeTransform D B Q i j ∈ completionIn K := by
  have hK : ∀ w ∈ K, w ∈ completionIn K := fun w hw => subset_closure hw
  have hQi := inv_apply_mem_subfield K.toSubfield Q hQ
  intro i j
  rw [Statement.gaugeTransform, Matrix.mul_apply]
  refine khat_sum_mem _ fun m _ => khat_mul_mem ?_ (hK _ (hQi m j))
  rw [Matrix.add_apply, Matrix.mul_apply]
  refine (K.toSubfield.topologicalClosure).add_mem (hK _ (hD _ (hQ i m))) ?_
  exact khat_sum_mem _ fun a _ => khat_mul_mem (hK _ (hQ i a)) (hB a m)

theorem connMatrixAt_moduleChangeOfBasis {A : AlgebroidData k Ω} (M : AlgebroidModule A) (Q : Matrix (Fin M.rank) (Fin M.rank) Ω) (X : Fin A.ρ → Ω) :
    (moduleChangeOfBasis M Q).connMatrixAt X = Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) Q := by
  show ∑ j, X j • Statement.gaugeTransform (A.basisAnchor j) (M.connMatrix j) Q = Statement.gaugeTransform (∑ j, X j • A.basisAnchor j) (∑ j, X j • M.connMatrix j) Q
  rw [gauge_sum_smul]

theorem isotropyActsNonNilpotently_moduleChangeOfBasis {A : AlgebroidData k Ω} (M : AlgebroidModule A) (hM : IsotropyActsNonNilpotently M) (Q : Matrix (Fin M.rank) (Fin M.rank) Ω)
    (hQ : IsUnit Q.det) : IsotropyActsNonNilpotently (moduleChangeOfBasis M Q) := by
  intro Y hY hnil
  apply hM Y hY
  rw [connMatrixAt_moduleChangeOfBasis, hY.1] at hnil
  have h00 : Statement.entrywiseDeriv (0 : Derivation k Ω Ω) Q = 0 := by ext i i'; simp [Statement.entrywiseDeriv]
  rw [Statement.gaugeTransform, h00, zero_add] at hnil
  obtain ⟨m, hm⟩ := hnil
  refine ⟨m, ?_⟩
  have h2 : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hQ
  have hpow : ∀ j : ℕ, (Q * M.connMatrixAt Y * Q⁻¹) ^ j = Q * M.connMatrixAt Y ^ j * Q⁻¹ := by
    intro j
    induction j with
    | zero => simp [mul_nonsing_inv Q hQ]
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q⁻¹ Q, h2, Matrix.one_mul]
  rw [hpow] at hm
  calc M.connMatrixAt Y ^ m = Q⁻¹ * (Q * M.connMatrixAt Y ^ m * Q⁻¹) * Q := by
        simp only [Matrix.mul_assoc]; rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    _ = 0 := by rw [hm]; simp

theorem gauge_mul_basis_eq_entrywiseDeriv_add_mul {n : Type} [Fintype n] [DecidableEq n] (D : Derivation k Ω Ω) (B P : Matrix n n Ω)
    (hP : IsUnit P.det) : Statement.gaugeTransform D B P * P = Statement.entrywiseDeriv D P + P * B := by
  rw [Statement.gaugeTransform, Matrix.mul_assoc, nonsing_inv_mul P hP, Matrix.mul_one]

theorem leibniz_change_of_basis {V : Type*} [AddCommGroup V] [Module Ω V] {q : ℕ} (L : V → V) (Dh : Derivation k Ω Ω)
    (w : Fin q → V)
    (hL : ∀ c : Fin q → Ω, L (∑ m, c m • w m) = ∑ m, (Dh (c m) • w m + c m • L (w m)))
    (B : Matrix (Fin q) (Fin q) Ω) (hB : ∀ a, L (w a) = ∑ b, B a b • w b)
    (R : Matrix (Fin q) (Fin q) Ω) (hR : IsUnit R.det) :
    ∀ a, L (∑ m, R a m • w m) = ∑ b, Statement.gaugeTransform Dh B R a b • ∑ m, R b m • w m := by
  intro a
  have hG : Statement.gaugeTransform Dh B R * R = Statement.entrywiseDeriv Dh R + R * B := gauge_mul_basis_eq_entrywiseDeriv_add_mul Dh B R hR
  rw [hL (R a)]
  simp only [hB, Finset.smul_sum, smul_smul]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun m b => (R a m * B m b) • w b)]
  rw [Finset.sum_comm (f := fun b m => (Statement.gaugeTransform Dh B R a b * R b m) • w m)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  have := congrFun (congrFun hG a) m
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply] at this
  rw [this]; rfl

theorem sum_smul_sum_smul_eq_mul {V : Type*} [AddCommGroup V] [Module Ω V] {q : ℕ} (w : Fin q → V) (Q P : Matrix (Fin q) (Fin q) Ω)
    (a : Fin q) : ∑ l, Q a l • ∑ m, P l m • w m = ∑ m, (Q * P) a m • w m := by
  simp only [Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem isIntegralMatrix_gauge_moduleChangeOfBasis {A : AlgebroidData k Ω} (M : AlgebroidModule A) (Q : Matrix (Fin M.rank) (Fin M.rank) Ω) (hQ : IsUnit Q.det)
    (X : Fin A.ρ → Ω) (P : Matrix (Fin M.rank) (Fin M.rank) Ω) (h : Statement.IsIntegralMatrix (Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) (P * Q))) :
    Statement.IsIntegralMatrix (Statement.gaugeTransform (A.anchor X) ((moduleChangeOfBasis M Q).connMatrixAt X) P) := by
  rw [connMatrixAt_moduleChangeOfBasis, gauge_gauge_eq_gauge_mul _ _ _ _ hQ]; exact h

end Foliation.AllRanks.Local.TerminalCase
