import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MonomialValue
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions

open Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0}
  {a b : ℕ} {x : Fin a → K} {W : Fin b → K}

lemma exists_valuation_eq_pow_of_mem_adjoinPowField (hW : ∀ i, v (W i) = 1) (hO : IsOrthogonal v (frobeniusImage p (⊤ : Subfield K)) (fun I : Fin b → Fin p => basisMonomial W I))
    {c : K} (hc : c ∈ adjoinPowField p W) (hc0 : c ≠ 0) : ∃ f : K, f ≠ 0 ∧ v c = v f ^ p := by
  obtain ⟨d, hd, rfl⟩ := (mem_adjoinPowField_iff).1 hc
  obtain ⟨I0, -, hI0⟩ := Finset.exists_max_image Finset.univ (fun I => v (d I)) Finset.univ_nonempty
  have hm : ∀ I : Fin b → Fin p, v (d I * basisMonomial W I) = v (d I) := fun I => by
    rw [map_mul, valuation_mon_eq_one v hW I, mul_one]
  have h1 := hO.2 d hd I0
  have h2 : v (∑ I, d I * basisMonomial W I) ≤ v (d I0) :=
    Valuation.map_sum_le v fun I _ => by rw [hm]; exact hI0 I (Finset.mem_univ _)
  rw [hm] at h1
  obtain ⟨f, -, hf⟩ := mem_frobeniusImage_iff.1 (hd I0)
  refine ⟨f, fun h => hc0 ?_, ?_⟩
  · have : v (∑ I, d I * basisMonomial W I) = 0 := by
      refine le_antisymm ?_ zero_le
      rw [← hf, h, zero_pow hp.out.ne_zero, map_zero] at h2; exact h2
    exact (Valuation.zero_iff v).1 this
  · rw [le_antisymm h2 h1, ← hf, map_pow]

theorem isOrthogonal_adjoinPowField_of_isValueIndependent (hx : IsValueIndependent p v x) (hW : ∀ i, v (W i) = 1)
    (hO : IsOrthogonal v (frobeniusImage p (⊤ : Subfield K)) (fun I : Fin b → Fin p => basisMonomial W I)) :
    IsOrthogonal v (adjoinPowField p W) (fun I : Fin a → Fin p => basisMonomial x I) := by
  classical
  refine ⟨fun I => basisMonomial_ne_zero hx.1 I, fun c hc J => ?_⟩
  obtain ⟨I0, -, hI0⟩ := Finset.exists_max_image Finset.univ (fun I => v (c I * basisMonomial x I))
    Finset.univ_nonempty
  by_cases h0 : v (c I0 * basisMonomial x I0) = 0
  · have := hI0 J (Finset.mem_univ _)
    rw [h0] at this
    exact this.trans zero_le
  have hne : ∀ I, v (c I * basisMonomial x I) ≠ 0 → v (c I * basisMonomial x I) = v (c I0 * basisMonomial x I0) → I = I0 := by
    intro I hI heq
    have hcI : c I ≠ 0 := fun h => hI (by rw [h, zero_mul, map_zero])
    have hcI0 : c I0 ≠ 0 := fun h => h0 (by rw [h, zero_mul, map_zero])
    obtain ⟨f, hf0, hf⟩ := exists_valuation_eq_pow_of_mem_adjoinPowField hW hO (hc I) hcI
    obtain ⟨f', hf0', hf'⟩ := exists_valuation_eq_pow_of_mem_adjoinPowField hW hO (hc I0) hcI0
    rw [map_mul, map_mul, hf, hf', mul_comm, mul_comm (v f' ^ p)] at heq
    exact hx.2 I I0 f f' hf0 hf0' heq
  have hsum : v (∑ I, c I * basisMonomial x I) = v (c I0 * basisMonomial x I0) := by
    refine Valuation.map_sum_eq_of_lt v (Finset.mem_univ _) fun I hI => ?_
    have hII0 : I ≠ I0 := by simpa using hI
    refine lt_of_le_of_ne (hI0 I (Finset.mem_univ _)) fun heq => hII0 (hne I ?_ heq)
    rw [heq]; exact h0
  rw [hsum]
  exact hI0 J (Finset.mem_univ _)

def finAddPiEquiv (a b p : ℕ) : (Fin (a + b) → Fin p) ≃ (Fin a → Fin p) × (Fin b → Fin p) where
  toFun I := (fun i => I (Fin.castAdd b i), fun j => I (Fin.natAdd a j))
  invFun q := Fin.append q.1 q.2
  left_inv I := Fin.append_castAdd_natAdd
  right_inv q := by ext <;> simp

lemma basisMonomial_append (I : Fin (a + b) → Fin p) :
    basisMonomial (Fin.append x W) I = basisMonomial x (finAddPiEquiv a b p I).1 * basisMonomial W (finAddPiEquiv a b p I).2 := by
  simp [basisMonomial, Fin.prod_univ_add, finAddPiEquiv]

theorem isOrthogonal_append (hx : IsValueIndependent p v x) (hW : ∀ i, v (W i) = 1)
    (hO : IsOrthogonal v (frobeniusImage p (⊤ : Subfield K)) (fun I : Fin b → Fin p => basisMonomial W I)) :
    IsOrthogonal v (frobeniusImage p (⊤ : Subfield K)) (fun I : Fin (a + b) → Fin p => basisMonomial (Fin.append x W) I) := by
  have hT := IsOrthogonal.mul_tower (isOrthogonal_adjoinPowField_of_isValueIndependent hx hW hO) hO (fun J => isPowCombination_basisMonomial J) frobeniusImage_le_adjoinPowField
  have := isOrthogonal_comp_equiv hT (finAddPiEquiv a b p)
  convert this using 2 with I
  simp [basisMonomial_append]

theorem exists_approx_basisMonomial_append (hx : IsValueIndependent p v x) (hxa : ∀ g, g ≠ 0 → IsMonomialValue p v x (v g))
    (hWa : ∀ u, v u ≤ 1 → ∃ a : (Fin b → Fin p) → K, (∀ I, v (a I) ≤ 1) ∧
        v (u - ∑ I, basisMonomial W I * a I ^ p) < 1)
    (g : K) (hg : g ≠ 0) :
    ∃ A : (Fin (a + b) → Fin p) → K, v (g - ∑ I, basisMonomial (Fin.append x W) I * A I ^ p) < v g := by
  classical
  obtain ⟨I, c, hc, hgv⟩ := hxa g hg
  set m := basisMonomial x I * c ^ p with hm
  have hm0 : m ≠ 0 := mul_ne_zero (basisMonomial_ne_zero hx.1 I) (pow_ne_zero _ hc)
  have hvm : v m = v g := by rw [hm, map_mul, map_pow, hgv]
  have hu : v (g / m) = 1 := by
    rw [map_div₀, hvm]; exact div_self ((Valuation.ne_zero_iff v).2 hg)
  obtain ⟨e, -, he⟩ := hWa (g / m) hu.le
  refine ⟨fun J => if (finAddPiEquiv a b p J).1 = I then c * e (finAddPiEquiv a b p J).2 else 0, ?_⟩
  have hsum : ∑ J, basisMonomial (Fin.append x W) J *
      (if (finAddPiEquiv a b p J).1 = I then c * e (finAddPiEquiv a b p J).2 else 0) ^ p =
      m * ∑ J, basisMonomial W J * e J ^ p := by
    rw [← (finAddPiEquiv a b p).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, basisMonomial_append]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single I (fun I' _ hI' => by simp [hI', zero_pow hp.out.ne_zero])
      (by simp)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [if_true, mul_pow, hm]
    ring
  rw [hsum]
  have : g - m * ∑ J, basisMonomial W J * e J ^ p = m * (g / m - ∑ J, basisMonomial W J * e J ^ p) := by
    field_simp
  rw [this, map_mul, hvm]
  calc v g * v (g / m - ∑ J, basisMonomial W J * e J ^ p) < v g * 1 :=
        mul_lt_mul_of_pos_left he (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hg))
    _ = v g := mul_one _

end Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions
