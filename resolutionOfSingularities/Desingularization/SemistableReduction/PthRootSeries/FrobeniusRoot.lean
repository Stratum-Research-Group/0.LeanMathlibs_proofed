import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution

section
variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

lemma coeff_mul_char_pow_char (g : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff (m * p) (g ^ p) = PowerSeries.coeff m g ^ p := by
  classical
  have hp0 : 0 < p := hp.out.pos
  set n := m * p with hn
  have e1 := congrArg (fun F : Polynomial R => F.coeff n) (PowerSeries.trunc_trunc_pow g (n + 1) p)
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, if_true] at e1
  rw [← e1, ← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_frobenius_expand p,
    Polynomial.coeff_map, hn, Polynomial.coeff_expand_mul hp0, frobenius_def,
    PowerSeries.coeff_trunc]
  have : m < m * p + 1 := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right m hp0)
  rw [if_pos this]

lemma coeff_mul_char_pow_pow_char_pow (g : PowerSeries R) (N m : ℕ) :
    PowerSeries.coeff (m * p ^ N) (g ^ p ^ N) = PowerSeries.coeff m g ^ p ^ N := by
  induction N generalizing m with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ← mul_assoc, pow_mul, coeff_mul_char_pow_char p, ih, ← pow_mul]

end

section
variable {Q : Type*} [Field Q] (p : ℕ) [hp : Fact p.Prime] [CharP Q p] [PerfectRing Q p]
  (N : ℕ) {CC AA : Subring Q} (hAC : ∀ y ∈ AA, y ^ p ^ N ∈ CC)

def frobeniusPowHom : AA →+* CC where
  toFun y := ⟨(y : Q) ^ p ^ N, hAC y y.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_pow]
  map_zero' := by ext; simp [zero_pow (pow_ne_zero N hp.out.ne_zero)]
  map_add' x y := by ext; simp [add_pow_char_pow]

noncomputable def frobeniusRoot (φ : CC →+* PowerSeries Q) : AA →+* PowerSeries Q :=
  (PowerSeries.map ((iterateFrobeniusEquiv Q p N).symm : Q →+* Q)).comp (φ.comp (frobeniusPowHom p N hAC))

variable (φ : CC →+* PowerSeries Q)

lemma coeff_frobeniusRoot (y : AA) (m : ℕ) : PowerSeries.coeff m (frobeniusRoot p N hAC φ y) =
    (iterateFrobeniusEquiv Q p N).symm (PowerSeries.coeff m (φ ⟨(y : Q) ^ p ^ N, hAC y y.2⟩)) := by
  simp [frobeniusRoot, frobeniusPowHom]

lemma coeff_frobeniusRoot_pow (y : AA) (m : ℕ) : PowerSeries.coeff m (frobeniusRoot p N hAC φ y) ^ p ^ N =
    PowerSeries.coeff m (φ ⟨(y : Q) ^ p ^ N, hAC y y.2⟩) := by
  rw [coeff_frobeniusRoot, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

lemma coeff_mul_char_pow_frobeniusRoot (y : Q) (hyA : y ∈ AA) (hyC : y ∈ CC) (m : ℕ) :
    PowerSeries.coeff (m * p ^ N) (frobeniusRoot p N hAC φ ⟨y, hyA⟩) = PowerSeries.coeff m (φ ⟨y, hyC⟩) := by
  rw [coeff_frobeniusRoot]
  have : (⟨y ^ p ^ N, hAC _ hyA⟩ : CC) = (⟨y, hyC⟩ : CC) ^ p ^ N := by ext; simp
  rw [this, map_pow, coeff_mul_char_pow_pow_char_pow p, ← iterateFrobeniusEquiv_def,
    RingEquiv.symm_apply_apply]

end

section
variable (p : ℕ) [hp : Fact p.Prime]

lemma exists_lt_one_le_mul_of_pow_char_pow_le {c : ℝ} (hc : c < 1) (N : ℕ) : ∃ c₁ : ℝ, c₁ < 1 ∧ 0 ≤ c₁ ∧ ∀ a y : ℝ, 0 ≤ a → 0 ≤ y →
    a ^ p ^ N ≤ c * y ^ p ^ N → a ≤ c₁ * y := by
  have hq : p ^ N ≠ 0 := pow_ne_zero N hp.out.ne_zero
  set c' := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt hc zero_lt_one
  refine ⟨c' ^ ((p ^ N : ℕ) : ℝ)⁻¹, ?_, Real.rpow_nonneg hc'0 _, fun a y ha hy h => ?_⟩
  · exact Real.rpow_lt_one hc'0 hc'1 (by positivity)
  · have h1 : (c' ^ ((p ^ N : ℕ) : ℝ)⁻¹ * y) ^ p ^ N = c' * y ^ p ^ N := by
      rw [mul_pow, ← Real.rpow_natCast (c' ^ _), ← Real.rpow_mul hc'0,
        inv_mul_cancel₀ (by exact_mod_cast hq), Real.rpow_one]
    have h2 : a ^ p ^ N ≤ (c' ^ ((p ^ N : ℕ) : ℝ)⁻¹ * y) ^ p ^ N := by
      rw [h1]; exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    exact (pow_le_pow_iff_left₀ ha (by positivity) hq).1 h2

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
