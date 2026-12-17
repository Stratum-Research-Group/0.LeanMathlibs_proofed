import Desingularization.CompleteValuedFields.UltrapowerNestedBalls

open Filter Topology Polynomial
open scoped NNReal

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

def constSeqHom : L →+* boundedSequences w where
  toFun a := ⟨fun _ => a, ⟨w a, fun _ => le_rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def ultrapowerClassHom : boundedSequences w →+* NormedUltrapower w :=
  (WithAbs.equiv (ultrapowerAbs w)).symm.toRingHom.comp (Ideal.Quotient.mk (nullIdeal w))

lemma ultrapowerClassHom_apply (f : boundedSequences w) : ultrapowerClassHom w f = ultrapowerClass w f := rfl

noncomputable def diagonalEmbedding : L →+* NormedUltrapower w := (ultrapowerClassHom w).comp (constSeqHom w)

lemma norm_diagonalEmbedding (a : L) : ‖diagonalEmbedding w a‖ = (w a : ℝ) := by
  show ‖ultrapowerClass w (constSeqHom w a)‖ = _
  rw [norm_ultrapowerClass]
  exact ultralimNorm_eq_of_tendsto w tendsto_const_nhds

def evalIndexHom (k : ℕ) : boundedSequences w →+* L := (Pi.evalRingHom (fun _ : ℕ => L) k).comp (boundedSequences w).subtype

lemma evalIndexHom_apply (k : ℕ) (f : boundedSequences w) : evalIndexHom w k f = (f : ℕ → L) k := rfl

lemma apply_root_le_of_coeff_le {d : ℕ} (b : ℕ → L) (y : L) (R : ℝ≥0) (hR : 1 ≤ R)
    (hb : ∀ i < d, w (b i) ≤ R) (hroot : y ^ d + ∑ i ∈ Finset.range d, b i * y ^ i = 0) :
    w y ≤ R := by
  by_contra h
  push_neg at h
  have hy1 : 1 < w y := lt_of_le_of_lt hR h
  have hy0 : 0 < w y := lt_trans zero_lt_one hy1
  have hlt : w (∑ i ∈ Finset.range d, b i * y ^ i) < w y ^ d := by
    apply Valuation.map_sum_lt w (pow_ne_zero _ hy0.ne')
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc w (b i) * w y ^ i ≤ R * w y ^ i := mul_le_mul_of_nonneg_right (hb i hi') (by positivity)
      _ < w y * w y ^ i := mul_lt_mul_of_pos_right h (pow_pos hy0 _)
      _ = w y ^ (i + 1) := by ring
      _ ≤ w y ^ d := pow_le_pow_right₀ hy1.le hi'
  have hlt' : w (∑ i ∈ Finset.range d, b i * y ^ i) < w (y ^ d) := by rw [map_pow]; exact hlt
  have := Valuation.map_add_eq_of_lt_left w hlt'
  rw [hroot, map_zero, map_pow] at this
  exact (pow_ne_zero _ hy0.ne') this.symm

theorem isAlgClosed_normedUltrapower [IsAlgClosed L] : IsAlgClosed (NormedUltrapower w) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hmon hirr
  set d := p.natDegree
  have hd : 0 < d := hmon.natDegree_pos.2 hirr.ne_one
  choose a ha using fun i => ultrapowerClass_surjective w (p.coeff i)
  choose Rb hRb using fun i => (a i).2
  let R : ℝ≥0 := ⟨1 + ∑ i ∈ Finset.range d, |Rb i|, by positivity⟩
  have hR1 : 1 ≤ R := by
    show (1 : ℝ) ≤ 1 + ∑ i ∈ Finset.range d, |Rb i|
    have : 0 ≤ ∑ i ∈ Finset.range d, |Rb i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hRa : ∀ i < d, ∀ k, w ((a i : ℕ → L) k) ≤ R := by
    intro i hi k
    rw [← NNReal.coe_le_coe]
    show (w ((a i : ℕ → L) k) : ℝ) ≤ 1 + ∑ i ∈ Finset.range d, |Rb i|
    have h1 : |Rb i| ≤ ∑ i ∈ Finset.range d, |Rb i| :=
      Finset.single_le_sum (f := fun i => |Rb i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 hi)
    linarith [hRb i k, le_abs_self (Rb i)]
  let q : ℕ → L[X] := fun k =>
    X ^ d + ∑ i ∈ Finset.range d, C ((a i : ℕ → L) k) * X ^ i
  have hsumdeg : ∀ k, (∑ i ∈ Finset.range d, C ((a i : ℕ → L) k) * X ^ i).degree <
      (X ^ d : L[X]).degree := by
    intro k
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi)
  have hqdeg : ∀ k, (q k).degree ≠ 0 := by
    intro k
    simp only [q]
    rw [degree_add_eq_left_of_degree_lt (hsumdeg k), degree_X_pow]
    exact_mod_cast hd.ne'
  choose y hy using fun k => IsAlgClosed.exists_root (q k) (hqdeg k)
  have hyeq : ∀ k, y k ^ d + ∑ i ∈ Finset.range d, (a i : ℕ → L) k * y k ^ i = 0 := by
    intro k
    have := hy k
    simpa [q, IsRoot, eval_finsetSum] using this
  have hyb : y ∈ boundedSequences w := ⟨R, fun k => by
    exact_mod_cast apply_root_le_of_coeff_le w (fun i => (a i : ℕ → L) k) (y k) R hR1 (fun i hi => hRa i hi k)
      (hyeq k)⟩
  set Y : boundedSequences w := ⟨y, hyb⟩
  refine ⟨ultrapowerClass w Y, ?_⟩
  have hp : p = X ^ d + ∑ i ∈ Finset.range d, C (p.coeff i) * X ^ i := hmon.as_sum
  have hz : Y ^ d + ∑ i ∈ Finset.range d, a i * Y ^ i = 0 := by
    apply Subtype.ext; funext k
    have h2 : evalIndexHom w k (Y ^ d + ∑ i ∈ Finset.range d, a i * Y ^ i) = 0 := by
      simp only [map_add, map_sum, map_mul, map_pow, evalIndexHom_apply]; exact hyeq k
    exact h2
  have e : (ultrapowerClass w Y) ^ d + ∑ i ∈ Finset.range d, p.coeff i * (ultrapowerClass w Y) ^ i =
      ultrapowerClassHom w (Y ^ d + ∑ i ∈ Finset.range d, a i * Y ^ i) := by
    have hsum : ultrapowerClassHom w (∑ i ∈ Finset.range d, a i * Y ^ i) =
        ∑ i ∈ Finset.range d, ultrapowerClassHom w (a i * Y ^ i) :=
      map_sum (ultrapowerClassHom w).toAddMonoidHom (fun i => a i * Y ^ i) (Finset.range d)
    rw [(ultrapowerClassHom w).map_add, hsum]
    simp only [map_mul (ultrapowerClassHom w), map_pow (ultrapowerClassHom w), ultrapowerClassHom_apply, ha]
  rw [hp, eval_add, eval_pow, eval_X, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [e, hz, map_zero]

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension
