import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveCharacters

open Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily

variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

theorem evalCharacter_X_pow_mul_map_iterateFrobenius {ι : Type*} [Fintype ι] (m : ℕ) (χ : ι → κ[X]) (z : ι → κ) :
    evalCharacter p (fun j => X ^ m * (χ j).map (iterateFrobenius κ p m)) z =
      iterateFrobenius κ p m (evalCharacter p χ z) := by
  unfold evalCharacter
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalAdditive_X_pow_mul, show z j ^ p ^ m = iterateFrobenius κ p m (z j) by
    rw [iterateFrobenius_def], evalAdditive_map]

theorem evalCharacter_sum_C_mul {ι σ : Type*} [Fintype ι] [Fintype σ] (b : σ → κ) (q : σ → ι → κ[X])
    (z : ι → κ) :
    evalCharacter p (fun j => ∑ m, C (b m) * q m j) z = ∑ m, b m * evalCharacter p (q m) z := by
  unfold evalCharacter
  simp only [evalAdditive_sum_left, evalAdditive_C_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem exists_normalized_evalCharacter_system {e : ℕ} (B : IntermediateField k κ) (ψb : Fin e → Fin e ⊕ Fin e → κ[X])
    (Dv : Fin e → ℕ) (a₁ a₂ : Matrix (Fin e) (Fin e) κ) (hB : ∀ l j, CoeffsMem (B : Set κ) (ψb l j))
    (h1 : IsUnit a₁) (h2 : IsUnit a₂) (hdeg : ∀ l j, (ψb l j).natDegree ≤ Dv l)
    (hlead : ∀ l j, (ψb l (Sum.inl j)).coeff (Dv l) = a₁ l j ^ p ^ Dv l ∧
      (ψb l (Sum.inr j)).coeff (Dv l) = a₂ l j ^ p ^ Dv l) (D : ℕ) (hD : ∀ l, Dv l ≤ D) :
    ∃ ψ' : Fin e → Fin e ⊕ Fin e → κ[X], (∀ l j, CoeffsMem (B : Set κ) (ψ' l j)) ∧
      (∀ l j, (ψ' l j).natDegree ≤ D) ∧
      (∀ l j, (ψ' l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
      (Matrix.of fun l j => (ψ' l (Sum.inl j)).coeff D).det ≠ 0 ∧
      ∀ z, (∀ l, evalCharacter p (ψ' l) z = 0) → ∀ l, evalCharacter p (ψb l) z = 0 := by
  classical
  set F := fun m => iterateFrobenius κ p m
  set ψ1 : Fin e → Fin e ⊕ Fin e → κ[X] := fun l j =>
    X ^ (D - Dv l) * (ψb l j).map (F (D - Dv l)) with hψ1
  have hc1 : ∀ l j n, (ψ1 l j).coeff n =
      if D - Dv l ≤ n then F (D - Dv l) ((ψb l j).coeff (n - (D - Dv l))) else 0 := fun l j n => by
    rw [hψ1]; dsimp only; rw [coeff_X_pow_mul', coeff_map]
  have hB1 : ∀ l j n, (ψ1 l j).coeff n ∈ B := fun l j n => by
    rw [hc1]; split_ifs
    · rw [iterateFrobenius_def]; exact pow_mem (hB l j _) _
    · exact zero_mem _
  have hdeg1 : ∀ l j, (ψ1 l j).natDegree ≤ D := fun l j => by
    rw [hψ1]; dsimp only
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_pow]
    have := (natDegree_map_le (f := F (D - Dv l)) (p := ψb l j)).trans (hdeg l j)
    have := hD l
    omega
  have hpow : ∀ l (c : κ), F (D - Dv l) (c ^ p ^ Dv l) = c ^ p ^ D := fun l c => by
    rw [iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (hD l)]
  have hlead1 : ∀ l j, (ψ1 l (Sum.inl j)).coeff D = a₁ l j ^ p ^ D ∧
      (ψ1 l (Sum.inr j)).coeff D = a₂ l j ^ p ^ D := fun l j => by
    rw [hc1, hc1, if_pos (Nat.sub_le _ _), if_pos (Nat.sub_le _ _),
      Nat.sub_sub_self (hD l), (hlead l j).1, (hlead l j).2, hpow, hpow]
    exact ⟨rfl, rfl⟩
  have hFinj : ∀ m, Function.Injective (F m) := fun m => (F m).injective
  set A1 : Matrix (Fin e) (Fin e) κ := a₁.map (F D) with hA1
  set A2 : Matrix (Fin e) (Fin e) κ := a₂.map (F D) with hA2
  have hdetA : ∀ a : Matrix (Fin e) (Fin e) κ, IsUnit a → (a.map (F D)).det ≠ 0 := fun a ha => by
    rw [show (a.map (F D)).det = F D a.det from (RingHom.map_det (F D) a).symm]
    intro h0
    have := hFinj D (h0.trans (map_zero _).symm)
    exact ((Matrix.isUnit_iff_isUnit_det a).1 ha).ne_zero this
  have hA2B : ∀ l j, A2 l j ∈ B := fun l j => by
    have := hB1 l (Sum.inr j) D
    rw [(hlead1 l j).2] at this
    rw [hA2, Matrix.map_apply, iterateFrobenius_def]; exact this
  set A2L : Matrix (Fin e) (Fin e) B := fun l j => ⟨A2 l j, hA2B l j⟩ with hA2L
  have hA2map : A2L.map B.val = A2 := by ext l j; rfl
  set Bm : Matrix (Fin e) (Fin e) κ := (A2.det)⁻¹ • A2.adjugate with hBm
  have hBA : Bm * A2 = 1 := by
    rw [hBm, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hdetA a₂ h2),
      one_smul]
  have hAB : A2 * Bm = 1 := mul_eq_one_comm.1 hBA
  have hBmB : ∀ l m, Bm l m ∈ B := fun l m => by
    have e1 : A2.adjugate = (A2L.adjugate).map B.val := by
      rw [← hA2map]; exact (RingHom.map_adjugate (B.val : B →+* κ) A2L).symm
    have e2 : A2.det = B.val A2L.det := by
      rw [← hA2map]; exact (RingHom.map_det (B.val : B →+* κ) A2L).symm
    rw [hBm, Matrix.smul_apply, e1, e2, Matrix.map_apply, smul_eq_mul]
    exact mul_mem (inv_mem (A2L.det).2) ((A2L.adjugate l m).2)
  refine ⟨fun l j => ∑ m, C (Bm l m) * ψ1 m j, fun l j n => ?_, fun l j => ?_, fun l j => ?_, ?_,
    fun z hz l => ?_⟩
  · rw [finsetSum_coeff]
    exact sum_mem fun m _ => by rw [coeff_C_mul]; exact mul_mem (hBmB l m) (hB1 m j n)
  · exact natDegree_sum_le_of_forall_le _ _ fun m _ => (natDegree_C_mul_le _ _).trans (hdeg1 m j)
  · simp only [finsetSum_coeff, coeff_C_mul, (hlead1 _ j).2]
    have := congrArg (fun M : Matrix (Fin e) (Fin e) κ => M l j) hBA
    simp only [Matrix.mul_apply, hA2, Matrix.map_apply, F, iterateFrobenius_def] at this
    rw [this, Matrix.one_apply]
  · have e : (Matrix.of fun l j => (∑ m, C (Bm l m) * ψ1 m (Sum.inl j)).coeff D) = Bm * A1 := by
      ext l j
      simp only [Matrix.of_apply, finsetSum_coeff, coeff_C_mul, (hlead1 _ j).1, Matrix.mul_apply,
        hA1, Matrix.map_apply, F, iterateFrobenius_def]
    rw [e, Matrix.det_mul]
    have hdB : Bm.det ≠ 0 := fun h0 => by
      have := congrArg Matrix.det hBA
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    exact mul_ne_zero hdB (hdetA a₁ h1)
  · have hv : ∀ l', ∑ m, Bm l' m * evalCharacter p (ψ1 m) z = 0 := fun l' => by
      rw [← evalCharacter_sum_C_mul]; exact hz l'
    have h0 : Bm.mulVec (fun m => evalCharacter p (ψ1 m) z) = 0 := funext fun l' => by
      rw [Matrix.mulVec, dotProduct]; exact hv l'
    have h3 : (fun m => evalCharacter p (ψ1 m) z) = 0 := by
      rw [← Matrix.one_mulVec (fun m => evalCharacter p (ψ1 m) z), ← hAB, ← Matrix.mulVec_mulVec, h0,
        Matrix.mulVec_zero]
    have h4 := congrFun h3 l
    simp only [Pi.zero_apply] at h4
    rw [hψ1] at h4
    dsimp only at h4
    rw [evalCharacter_X_pow_mul_map_iterateFrobenius] at h4
    exact hFinj _ (h4.trans (map_zero _).symm)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
