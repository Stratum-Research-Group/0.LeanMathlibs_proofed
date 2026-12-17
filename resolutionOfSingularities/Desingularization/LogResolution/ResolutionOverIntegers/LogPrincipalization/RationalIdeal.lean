import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  {F : EquivariantBoundaryVariety Λ K 0} (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ)

theorem one_le_mul_of_one_le_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  simpa using Nat.mul_le_mul ha hb

def rationalIdealOne : RationalIdeal F := ⟨unitIdeal, 1, isAdmissibleIdeal_unitIdeal hM, le_rfl⟩

def boundaryRationalIdeal : RationalIdeal F := ⟨F.π, 1, isAdmissibleIdeal_boundaryIdeal hM, le_rfl⟩

def rationalIdealMul (a b : RationalIdeal F) : RationalIdeal F :=
  ⟨idealMul (idealPow a.J b.D) (idealPow b.J a.D), a.D * b.D,
    (isAdmissibleIdeal_mul_add_pow hM ((isAdmissibleIdeal_mul_add_pow hM a.hJ a.hJ).2.2 b.D) ((isAdmissibleIdeal_mul_add_pow hM b.hJ b.hJ).2.2 a.D)).1, one_le_mul_of_one_le_of_one_le a.hD b.hD⟩

def rationalIdealSup (a b : RationalIdeal F) : RationalIdeal F :=
  ⟨idealAdd (idealPow a.J b.D) (idealPow b.J a.D), a.D * b.D,
    (isAdmissibleIdeal_mul_add_pow hM ((isAdmissibleIdeal_mul_add_pow hM a.hJ a.hJ).2.2 b.D) ((isAdmissibleIdeal_mul_add_pow hM b.hJ b.hJ).2.2 a.D)).2.1, one_le_mul_of_one_le_of_one_le a.hD b.hD⟩

def rationalIdealPow (a : RationalIdeal F) (q : {q : ℚ // 0 < q}) : RationalIdeal F :=
  ⟨idealPow a.J q.1.num.toNat, a.D * q.1.den, (isAdmissibleIdeal_mul_add_pow hM a.hJ a.hJ).2.2 _, one_le_mul_of_one_le_of_one_le a.hD q.1.pos⟩

theorem denom_ne_zero (a : RationalIdeal F) : (a.D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := a.hD; omega)

theorem log_max {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

include hP hM
theorem logNorm_rationalIdealOne (w : NormSphere F) : logNorm (rationalIdealOne hM) w = 0 := by
  show Real.log (idealNorm F.X unitIdeal w.1) / ((1 : ℕ) : ℝ) = 0
  rw [idealNorm_unitIdeal hP hM]; simp

theorem logNorm_boundaryRationalIdeal (w : NormSphere F) : logNorm (boundaryRationalIdeal hM) w = -1 := by
  show Real.log (idealNorm F.X F.π w.1) / ((1 : ℕ) : ℝ) = -1
  rw [w.2.2]; simp

theorem logNorm_nonpos (a : RationalIdeal F) (w : NormSphere F) : logNorm a w ≤ 0 := by
  obtain ⟨h0, h1⟩ := idealNorm_nonneg_and_le_one hP hM a.hJ w
  exact div_nonpos_iff.2 (Or.inr ⟨Real.log_nonpos h0 h1, Nat.cast_nonneg _⟩)

theorem logNorm_rationalIdealMul (a b : RationalIdeal F) (w : NormSphere F) : logNorm (rationalIdealMul hM a b) w = logNorm a w + logNorm b w := by
  show Real.log (idealNorm F.X (idealMul (idealPow a.J b.D) (idealPow b.J a.D)) w.1) / ((a.D * b.D : ℕ) : ℝ) =
    Real.log (idealNorm F.X a.J w.1) / a.D + Real.log (idealNorm F.X b.J w.1) / b.D
  have ha := idealNorm_pos_of_isAdmissibleIdeal hM a.hJ w
  have hb := idealNorm_pos_of_isAdmissibleIdeal hM b.hJ w
  rw [idealNorm_idealMul hP hM ((isAdmissibleIdeal_mul_add_pow hM a.hJ a.hJ).2.2 b.D) ((isAdmissibleIdeal_mul_add_pow hM b.hJ b.hJ).2.2 a.D),
    idealNorm_idealPow hP hM a.hJ, idealNorm_idealPow hP hM b.hJ,
    Real.log_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'), Real.log_pow, Real.log_pow]
  have := denom_ne_zero a; have := denom_ne_zero b
  push_cast
  field_simp

theorem logNorm_rationalIdealSup (a b : RationalIdeal F) (w : NormSphere F) : logNorm (rationalIdealSup hM a b) w = max (logNorm a w) (logNorm b w) := by
  show Real.log (idealNorm F.X (idealAdd (idealPow a.J b.D) (idealPow b.J a.D)) w.1) / ((a.D * b.D : ℕ) : ℝ) =
    max (Real.log (idealNorm F.X a.J w.1) / a.D) (Real.log (idealNorm F.X b.J w.1) / b.D)
  have ha := idealNorm_pos_of_isAdmissibleIdeal hM a.hJ w
  have hb := idealNorm_pos_of_isAdmissibleIdeal hM b.hJ w
  rw [idealNorm_idealAdd hP hM ((isAdmissibleIdeal_mul_add_pow hM a.hJ a.hJ).2.2 b.D) ((isAdmissibleIdeal_mul_add_pow hM b.hJ b.hJ).2.2 a.D),
    idealNorm_idealPow hP hM a.hJ, idealNorm_idealPow hP hM b.hJ]
  generalize idealNorm F.X a.J w.1 = x at ha ⊢
  generalize idealNorm F.X b.J w.1 = y at hb ⊢
  rw [log_max (pow_pos ha _) (pow_pos hb _), Real.log_pow, Real.log_pow]
  have h1 := denom_ne_zero a; have h2 := denom_ne_zero b
  have k1 : Real.log x / a.D = (b.D * Real.log x) / ((a.D * b.D : ℕ) : ℝ) := by
    push_cast; field_simp
  have k2 : Real.log y / b.D = (a.D * Real.log y) / ((a.D * b.D : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [k1, k2, max_div_div_right (Nat.cast_nonneg _)]

theorem logNorm_rationalIdealPow (a : RationalIdeal F) (q : {q : ℚ // 0 < q}) (w : NormSphere F) : logNorm (rationalIdealPow hM a q) w = (q.1 : ℝ) * logNorm a w := by
  show Real.log (idealNorm F.X (idealPow a.J q.1.num.toNat) w.1) / ((a.D * q.1.den : ℕ) : ℝ) =
    (q.1 : ℝ) * (Real.log (idealNorm F.X a.J w.1) / a.D)
  rw [idealNorm_idealPow hP hM a.hJ, Real.log_pow]
  have hn : ((q.1.num.toNat : ℕ) : ℝ) = (q.1.num : ℝ) := by
    have : (0 : ℤ) ≤ q.1.num := (Rat.num_pos.2 q.2).le
    exact_mod_cast Int.toNat_of_nonneg this
  rw [hn, Rat.cast_def]
  have := denom_ne_zero a
  have hd : (q.1.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.1.den_nz
  push_cast
  field_simp

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels
