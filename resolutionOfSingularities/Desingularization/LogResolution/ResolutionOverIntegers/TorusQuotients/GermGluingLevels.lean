import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealGluing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels Set
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
  {F : EquivariantBoundaryVariety Λ K 0} (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) (h : NormSphereGermAxioms F)

variable (F) in
def levelIdeal (A : IdealSheaf Λ K) (n m : ℕ) : IdealSheaf Λ K := idealMul (idealPow A n) (idealPow F.π m)

include h in
theorem sectionCondition_mul {s : StableModel F} {I J : IdealSheaf Λ K} {w : NormSphere F} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J)
    (a : IsMonomiallyBoundedAt s I w) (b : IsMonomiallyBoundedAt s J w) : IsMonomiallyBoundedAt s (idealMul I J) w :=
  (h.2.2.2.2.2.1 s I J w hI hJ).2 ⟨a, b⟩

include h in
theorem sectionCondition_add {s : StableModel F} {I J : IdealSheaf Λ K} {w : NormSphere F} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J)
    (a : IsMonomiallyBoundedAt s I w) (b : IsMonomiallyBoundedAt s J w) : IsMonomiallyBoundedAt s (idealAdd I J) w :=
  h.2.2.2.2.2.2.1 s I J w hI hJ a b

include h in
theorem sectionCondition_pow {s : StableModel F} {I : IdealSheaf Λ K} {w : NormSphere F} (hI : F.IsAdmissibleIdeal F.X I) {n : ℕ} (hn : 0 < n)
    (a : IsMonomiallyBoundedAt s I w) : IsMonomiallyBoundedAt s (idealPow I n) w :=
  (h.2.2.2.2.2.2.2.1 s I n w hI hn).2 a

include hP hM h in
theorem sectionCondition_boundaryIdeal {s : StableModel F} {I : IdealSheaf Λ K} {w : NormSphere F} (a : IsMonomiallyBoundedAt s I w) : IsMonomiallyBoundedAt s F.π w :=
  (h.2.2.2.1 s w (isMonomiallyBoundedAt_unitIdeal hP hM a)).2

include h in
theorem equivalent_trans {r B s : StableModel F} {w : NormSphere F} (h1 : IsMutuallyBoundedAt r B w) (h2 : IsMutuallyBoundedAt B s w) : IsMutuallyBoundedAt r s w :=
  ⟨h.2.2.2.2.1 B r s.1 w s.2 h1.1 h2.1, h.2.2.2.2.1 B s r.1 w r.2 h2.2 h1.2⟩

include hM in
theorem idealCondition_level {A : IdealSheaf Λ K} (hA : F.IsAdmissibleIdeal F.X A) (n m : ℕ) : F.IsAdmissibleIdeal F.X (levelIdeal F A n m) :=
  (isAdmissibleIdeal_mul_add_pow hM ((isAdmissibleIdeal_mul_add_pow hM hA hA).2.2 n) ((isAdmissibleIdeal_mul_add_pow hM (isAdmissibleIdeal_boundaryIdeal hM) (isAdmissibleIdeal_boundaryIdeal hM)).2.2 m)).1

include hP hM h in
theorem sectionCondition_level {s : StableModel F} {A : IdealSheaf Λ K} {w : NormSphere F} (hA : F.IsAdmissibleIdeal F.X A) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (pa : IsMonomiallyBoundedAt s A w) : IsMonomiallyBoundedAt s (levelIdeal F A n m) w :=
  sectionCondition_mul h ((isAdmissibleIdeal_mul_add_pow hM hA hA).2.2 n) ((isAdmissibleIdeal_mul_add_pow hM (isAdmissibleIdeal_boundaryIdeal hM) (isAdmissibleIdeal_boundaryIdeal hM)).2.2 m) (sectionCondition_pow h hA hn pa)
    (sectionCondition_pow h (isAdmissibleIdeal_boundaryIdeal hM) hm (sectionCondition_boundaryIdeal hP hM h pa))

include hM in
theorem idealCondition_glue {α β : IdealSheaf Λ K} (hα : F.IsAdmissibleIdeal F.X α) (hβ : F.IsAdmissibleIdeal F.X β) : F.IsAdmissibleIdeal F.X (gluingIdeal F α β) := by
  have m := fun {I J : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) => (isAdmissibleIdeal_mul_add_pow hM hI hJ).1
  have ad := fun {I J : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) => (isAdmissibleIdeal_mul_add_pow hM hI hJ).2.1
  exact m (m hα hβ) (m (ad hα (m hβ (isAdmissibleIdeal_boundaryIdeal hM))) (ad (m hα (isAdmissibleIdeal_boundaryIdeal hM)) hβ))

include hP hM h in
theorem sectionCondition_glue {s : StableModel F} {α β : IdealSheaf Λ K} {w : NormSphere F} (hα : F.IsAdmissibleIdeal F.X α) (hβ : F.IsAdmissibleIdeal F.X β)
    (pa : IsMonomiallyBoundedAt s α w) (pb : IsMonomiallyBoundedAt s β w) : IsMonomiallyBoundedAt s (gluingIdeal F α β) w := by
  have m := fun {I J : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) => (isAdmissibleIdeal_mul_add_pow hM hI hJ).1
  have ad := fun {I J : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) => (isAdmissibleIdeal_mul_add_pow hM hI hJ).2.1
  have pp := sectionCondition_boundaryIdeal hP hM h pa
  have hp := isAdmissibleIdeal_boundaryIdeal hM (F := F)
  exact sectionCondition_mul h (m hα hβ) (m (ad hα (m hβ hp)) (ad (m hα hp) hβ)) (sectionCondition_mul h hα hβ pa pb)
    (sectionCondition_mul h (ad hα (m hβ hp)) (ad (m hα hp) hβ)
      (sectionCondition_add h hα (m hβ hp) pa (sectionCondition_mul h hβ hp pb pp))
      (sectionCondition_add h (m hα hp) hβ (sectionCondition_mul h hα hp pa pp) pb))

include hP hM in
theorem idealNorm_level {A : IdealSheaf Λ K} (hA : F.IsAdmissibleIdeal F.X A) (n m : ℕ) (w : NormSphere F) :
    idealNorm F.X (levelIdeal F A n m) w.1 = idealNorm F.X A w.1 ^ n * Real.exp (-1) ^ m := by
  rw [levelIdeal, idealNorm_idealMul hP hM ((isAdmissibleIdeal_mul_add_pow hM hA hA).2.2 n) ((isAdmissibleIdeal_mul_add_pow hM (isAdmissibleIdeal_boundaryIdeal hM) (isAdmissibleIdeal_boundaryIdeal hM)).2.2 m), idealNorm_idealPow hP hM hA,
    idealNorm_idealPow hP hM (isAdmissibleIdeal_boundaryIdeal hM), w.2.2]

include hM in
theorem idealNorm_eq_exp_mul (a : RationalIdeal F) (w : NormSphere F) : idealNorm F.X a.J w.1 = Real.exp (a.D * logNorm a w) := by
  have hx : (a.D : ℝ) * (Real.log (idealNorm F.X a.J w.1) / a.D) = Real.log (idealNorm F.X a.J w.1) := by
    field_simp [denom_ne_zero a]
  unfold logNorm
  rw [hx, Real.exp_log (idealNorm_pos_of_isAdmissibleIdeal hM a.hJ w)]

theorem one_le_mul_degree (a b : RationalIdeal F) : (1 : ℝ) ≤ (a.D : ℝ) * b.D := by
  have h1 : 1 ≤ a.D * b.D := by simpa using Nat.mul_le_mul a.hD b.hD
  exact_mod_cast h1

include hP hM in
theorem idealNorm_level_lt_of_lt_sub_one (a b : RationalIdeal F) (w : NormSphere F) (N U U' : ℕ) (k : ℤ) (hk : (U' : ℤ) = U + k)
    (hw : (N : ℝ) * (logNorm a w - logNorm b w) < k - 1) :
    idealNorm F.X (levelIdeal F a.J (N * b.D) (U' * (a.D * b.D))) w.1 <
      idealNorm F.X (idealMul (levelIdeal F b.J (N * a.D) (U * (a.D * b.D))) F.π) w.1 := by
  rw [idealNorm_idealMul hP hM (idealCondition_level hM b.hJ _ _) (isAdmissibleIdeal_boundaryIdeal hM), idealNorm_level hP hM a.hJ, idealNorm_level hP hM b.hJ, w.2.2,
    idealNorm_eq_exp_mul hM a, idealNorm_eq_exp_mul hM b]
  simp only [← Real.exp_nat_mul, ← Real.exp_add]
  rw [Real.exp_lt_exp]
  have hk' : (U' : ℝ) = U + k := by exact_mod_cast hk
  have hD := one_le_mul_degree a b
  have hmul := mul_lt_mul_of_pos_left hw (by linarith : (0 : ℝ) < a.D * b.D)
  push_cast
  rw [hk']
  nlinarith

include hP hM in
theorem idealNorm_level_lt_of_add_one_lt (a b : RationalIdeal F) (w : NormSphere F) (N U U' : ℕ) (k : ℤ) (hk : (U' : ℤ) = U + k)
    (hw : (k : ℝ) + 1 < N * (logNorm a w - logNorm b w)) :
    idealNorm F.X (levelIdeal F b.J (N * a.D) (U * (a.D * b.D))) w.1 <
      idealNorm F.X (idealMul (levelIdeal F a.J (N * b.D) (U' * (a.D * b.D))) F.π) w.1 := by
  rw [idealNorm_idealMul hP hM (idealCondition_level hM a.hJ _ _) (isAdmissibleIdeal_boundaryIdeal hM), idealNorm_level hP hM a.hJ, idealNorm_level hP hM b.hJ, w.2.2,
    idealNorm_eq_exp_mul hM a, idealNorm_eq_exp_mul hM b]
  simp only [← Real.exp_nat_mul, ← Real.exp_add]
  rw [Real.exp_lt_exp]
  have hk' : (U' : ℝ) = U + k := by exact_mod_cast hk
  have hD := one_le_mul_degree a b
  have hmul := mul_lt_mul_of_pos_left hw (by linarith : (0 : ℝ) < a.D * b.D)
  push_cast
  rw [hk']
  nlinarith

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealGluing
