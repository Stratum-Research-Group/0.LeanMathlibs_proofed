import Mathlib
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def dualNumber (a b : Ω) : TrivSqZeroExt Ω Ω := (a, b)
@[simp] theorem dualNumber_fst (a b : Ω) : (dualNumber a b).fst = a := rfl
@[simp] theorem dualNumber_snd (a b : Ω) : (dualNumber a b).snd = b := rfl

def dualNumberHom {F : IntermediateField k Ω} (D : Derivation k F Ω) : F →+* TrivSqZeroExt Ω Ω where
  toFun f := dualNumber (f : Ω) (D f)
  map_one' := by ext <;> simp [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one]
  map_mul' a b := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, dualNumber_fst, dualNumber_snd, D.leibniz,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [Algebra.smul_def, Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

variable {F : IntermediateField k Ω} {N : ℕ}

noncomputable def dualEval (D : Derivation k F Ω) (x l : Fin N → Ω) : MvPolynomial (Fin N) F →+* TrivSqZeroExt Ω Ω :=
  eval₂Hom (dualNumberHom D) fun i => dualNumber (x i) (l i * x i)

theorem dualEval_fst (D : Derivation k F Ω) (x l : Fin N → Ω) (p : MvPolynomial (Fin N) F) :
    (dualEval D x l p).fst = eval₂ (algebraMap F Ω) x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dualEval, dualNumberHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, TrivSqZeroExt.fst_mul, eval₂_mul, eval₂_X]
    rw [hp]; simp [dualEval]

theorem dualNumber_pow (a b : Ω) (n : ℕ) :
    dualNumber a (b * a) ^ n = dualNumber (a ^ n) ((n : Ω) * b * a ^ n) := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp [pow_succ]
    · simp only [TrivSqZeroExt.snd_mul, dualNumber_fst, dualNumber_snd, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      push_cast; ring

theorem prod_dualNumber_pow (x l : Fin N → Ω) (d : Fin N → ℕ) (s : Finset (Fin N)) :
    ∏ i ∈ s, dualNumber (x i) (l i * x i) ^ d i =
      dualNumber (∏ i ∈ s, x i ^ d i) ((∑ i ∈ s, (d i : Ω) * l i) * ∏ i ∈ s, x i ^ d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, dualNumber_pow, Finset.prod_insert hj, Finset.sum_insert hj]
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, dualNumber_fst, dualNumber_snd, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring

theorem dualEval_snd (D : Derivation k F Ω) (x l : Fin N → Ω) (p : MvPolynomial (Fin N) F) :
    (dualEval D x l p).snd = ∑ d ∈ p.support,
      (D (p.coeff d) + ((p.coeff d : F) : Ω) * ∑ i, (d i : Ω) * l i) * ∏ i, x i ^ d i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [dualEval, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), prod_dualNumber_pow]
  simp only [TrivSqZeroExt.snd_mul, dualNumber_fst, dualNumber_snd, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, dualNumberHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  ring

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {F : IntermediateField k Ω} {N : ℕ}

theorem nnnorm_sum_natCast_mul_le (l : Fin N → Ω) (M : ℝ≥0) (hl : ∀ i, ‖l i‖₊ ≤ M) (d : Fin N →₀ ℕ) :
    ‖∑ i, (d i : Ω) * l i‖₊ ≤ M := by
  apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
  intro i _
  rw [nnnorm_mul]
  have h1 : ‖(d i : Ω)‖₊ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one Ω (d i)
    exact_mod_cast this
  calc ‖(d i : Ω)‖₊ * ‖l i‖₊ ≤ 1 * M := mul_le_mul h1 (hl i) bot_le bot_le
    _ = M := one_mul M

theorem nnnorm_dualEval_snd_le (D : Derivation k F Ω) (x l : Fin N → Ω) (M B : ℝ≥0)
    (hD : ∀ f : F, ‖D f‖₊ ≤ M * ‖(f : Ω)‖₊) (hl : ∀ i, ‖l i‖₊ ≤ M) (p : MvPolynomial (Fin N) F)
    (hB : ∀ d, ‖((p.coeff d : F) : Ω)‖₊ * ∏ i, ‖x i‖₊ ^ d i ≤ B) :
    ‖(dualEval D x l p).snd‖₊ ≤ M * B := by
  rw [dualEval_snd]
  apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
  intro d _
  rw [nnnorm_mul, nnnorm_prod]
  simp only [nnnorm_pow]
  have h1 : ‖D (p.coeff d) + ((p.coeff d : F) : Ω) * ∑ i, (d i : Ω) * l i‖₊ ≤ M * ‖((p.coeff d : F) : Ω)‖₊ := by
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le (hD _) ?_)
    rw [nnnorm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (nnnorm_sum_natCast_mul_le l M hl d) bot_le
  calc _ ≤ M * ‖((p.coeff d : F) : Ω)‖₊ * ∏ i, ‖x i‖₊ ^ d i := mul_le_mul_of_nonneg_right h1 bot_le
    _ = M * (‖((p.coeff d : F) : Ω)‖₊ * ∏ i, ‖x i‖₊ ^ d i) := mul_assoc _ _ _
    _ ≤ M * B := mul_le_mul_of_nonneg_left (hB d) bot_le

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
