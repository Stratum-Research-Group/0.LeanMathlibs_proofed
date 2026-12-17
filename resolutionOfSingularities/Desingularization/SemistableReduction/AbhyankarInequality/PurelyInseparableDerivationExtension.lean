import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.DerivationExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable (K : IntermediateField k Ω) (D : Derivation k K Ω) (z v : Ω)

noncomputable def extendOnPolyCoeffs (P : K[X]) : Ω := P.sum fun n c => D c * z ^ n

noncomputable def extendOnPoly (P : K[X]) : Ω := extendOnPolyCoeffs K D z P + aeval z (derivative P) * v

lemma extendOnPolyCoeffs_add (P Q : K[X]) : extendOnPolyCoeffs K D z (P + Q) = extendOnPolyCoeffs K D z P + extendOnPolyCoeffs K D z Q := by
  unfold extendOnPolyCoeffs
  rw [Polynomial.sum_add_index] <;> intros <;> simp [add_mul]

lemma extendOnPolyCoeffs_monomial (n : ℕ) (c : K) : extendOnPolyCoeffs K D z (monomial n c) = D c * z ^ n := by
  unfold extendOnPolyCoeffs
  exact Polynomial.sum_monomial_index _ _ (by simp)

lemma extendOnPolyCoeffs_mul (P Q : K[X]) :
    extendOnPolyCoeffs K D z (P * Q) = aeval z P * extendOnPolyCoeffs K D z Q + aeval z Q * extendOnPolyCoeffs K D z P := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [add_mul, extendOnPolyCoeffs_add, h₁, h₂, map_add]; ring
  | monomial m a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ => simp only [mul_add, extendOnPolyCoeffs_add, h₁, h₂, map_add]; ring
    | monomial n b =>
      rw [monomial_mul_monomial, extendOnPolyCoeffs_monomial, extendOnPolyCoeffs_monomial, extendOnPolyCoeffs_monomial, Derivation.leibniz]
      simp only [aeval_monomial, Algebra.smul_def]
      ring

lemma extendOnPoly_add (P Q : K[X]) : extendOnPoly K D z v (P + Q) = extendOnPoly K D z v P + extendOnPoly K D z v Q := by
  simp only [extendOnPoly, extendOnPolyCoeffs_add, map_add]; ring_nf

lemma extendOnPoly_mul (P Q : K[X]) :
    extendOnPoly K D z v (P * Q) = aeval z P * extendOnPoly K D z v Q + aeval z Q * extendOnPoly K D z v P := by
  simp only [extendOnPoly, extendOnPolyCoeffs_mul, derivative_mul, map_add, map_mul]; ring

lemma extendOnPoly_C (c : K) : extendOnPoly K D z v (C c) = D c := by
  rw [extendOnPoly, ← monomial_zero_left, extendOnPolyCoeffs_monomial, monomial_zero_left, derivative_C]; simp

lemma extendOnPoly_X : extendOnPoly K D z v X = v := by
  have : (X : K[X]) = monomial 1 1 := (monomial_one_one_eq_X).symm
  rw [extendOnPoly, this, extendOnPolyCoeffs_monomial, ← this, derivative_X]; simp

end

section
variable (K : IntermediateField k Ω) (D : Derivation k K Ω) (z v : Ω)

lemma extendOnPoly_smul (r : k) (P : K[X]) : extendOnPoly K D z v (r • P) = r • extendOnPoly K D z v P := by
  rw [← algebraMap_smul K r P, smul_eq_C_mul, extendOnPoly_mul, extendOnPoly_C, Derivation.map_algebraMap, aeval_C,
    Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  ring

lemma extendOnPoly_sub (P Q : K[X]) : extendOnPoly K D z v (P - Q) = extendOnPoly K D z v P - extendOnPoly K D z v Q := by
  have := extendOnPoly_add K D z v (P - Q) Q
  rw [sub_add_cancel] at this
  rw [this]; ring

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

lemma natCast_char_eq_zero : (p : K) = 0 := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  apply Subtype.ext
  simp

lemma X_pow_sub_C_eq_minpoly (hz : z ∉ K) (hzp : z ^ p ∈ K) :
    (X ^ p - C (⟨z ^ p, hzp⟩ : K) : K[X]) = minpoly K z := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  apply minpoly.eq_of_irreducible_of_monic
  · apply X_pow_sub_C_irreducible_of_prime hp.out
    intro b hb
    apply hz
    have h1 : ((b : Ω) - z) ^ p = 0 := by
      rw [sub_pow_char]
      have := congrArg (fun x : K => (x : Ω)) hb
      simp only [IntermediateField.coe_pow] at this
      rw [this]; simp
    have := pow_eq_zero_iff (n := p) (hp.out.ne_zero) |>.1 h1
    rw [← sub_eq_zero.1 this]; exact b.2
  · simp
  · exact monic_X_pow_sub_C _ hp.out.ne_zero

lemma isAlgebraic_of_pow_mem (hz : z ∉ K) (hzp : z ^ p ∈ K) : IsAlgebraic K z := by
  refine ⟨X ^ p - C (⟨z ^ p, hzp⟩ : K), X_pow_sub_C_ne_zero hp.out.pos _, ?_⟩
  simp

lemma extendOnPoly_eq_zero_of_aeval_eq_zero (hz : z ∉ K) (hzp : z ^ p ∈ K) (hD : D ⟨z ^ p, hzp⟩ = 0) (R : K[X])
    (hR : aeval z R = 0) : extendOnPoly K D z v R = 0 := by
  obtain ⟨Q, rfl⟩ := minpoly.dvd K z hR
  rw [← X_pow_sub_C_eq_minpoly K z hz hzp, extendOnPoly_mul]
  have h0 : aeval z (X ^ p - C (⟨z ^ p, hzp⟩ : K) : K[X]) = 0 := by simp
  have h1 : extendOnPoly K D z v (X ^ p - C (⟨z ^ p, hzp⟩ : K) : K[X]) = 0 := by
    have : (X ^ p - C (⟨z ^ p, hzp⟩ : K) : K[X]) = monomial p 1 + monomial 0 (-⟨z ^ p, hzp⟩) := by
      rw [sub_eq_add_neg, ← C_neg, X_pow_eq_monomial, ← monomial_zero_left]
    rw [extendOnPoly, this, extendOnPolyCoeffs_add, extendOnPolyCoeffs_monomial, extendOnPolyCoeffs_monomial, ← this, derivative_sub, derivative_X_pow,
      derivative_C, natCast_char_eq_zero K (p := p)]
    simp [hD]
  rw [h0, h1]; ring

lemma mem_adjoin_simple_iff_exists_aeval (hz : z ∉ K) (hzp : z ^ p ∈ K) (x : Ω) :
    x ∈ K⟮z⟯ ↔ ∃ P : K[X], aeval z P = x := by
  rw [← IntermediateField.mem_toSubalgebra,
    adjoin_simple_toSubalgebra_of_isAlgebraic (isAlgebraic_of_pow_mem (p := p) K z hz hzp),
    Algebra.adjoin_singleton_eq_range_aeval]
  simp [AlgHom.mem_range]

end

section
variable (K : IntermediateField k Ω) (D : Derivation k K Ω) (z v : Ω)
variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

noncomputable def extendDerivationFun (hz : z ∉ K) (hzp : z ^ p ∈ K) (x : (K⟮z⟯).restrictScalars k) : Ω :=
  extendOnPoly K D z v (Classical.choose ((mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp x).1 x.2))

lemma extendDerivationFun_eq_extendOnPoly (hz : z ∉ K) (hzp : z ^ p ∈ K) (hD : D ⟨z ^ p, hzp⟩ = 0)
    (x : (K⟮z⟯).restrictScalars k) (P : K[X]) (hx : aeval z P = x) :
    extendDerivationFun K D z v hz hzp x = extendOnPoly K D z v P := by
  have hQ := Classical.choose_spec ((mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp x).1 x.2)
  unfold extendDerivationFun
  have h0 := extendOnPoly_eq_zero_of_aeval_eq_zero K D z v hz hzp hD (Classical.choose ((mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp x).1 x.2) - P)
    (by rw [map_sub, hQ, hx, sub_self])
  rw [extendOnPoly_sub] at h0
  exact sub_eq_zero.1 h0

noncomputable def extendDerivation (hz : z ∉ K) (hzp : z ^ p ∈ K) (hD : D ⟨z ^ p, hzp⟩ = 0) :
    Derivation k ((K⟮z⟯).restrictScalars k) Ω :=
  Derivation.mk'
    { toFun := extendDerivationFun K D z v hz hzp
      map_add' := fun x y => by
        obtain ⟨P, hP⟩ := (mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp x).1 x.2
        obtain ⟨Q, hQ⟩ := (mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp y).1 y.2
        rw [extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD x P hP, extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD y Q hQ,
          extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD (x + y) (P + Q) (by simp [hP, hQ]), extendOnPoly_add]
      map_smul' := fun r x => by
        obtain ⟨P, hP⟩ := (mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp x).1 x.2
        rw [extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD x P hP,
          extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD (r • x) (r • P) (by rw [← algebraMap_smul K r P, map_smul, hP, algebraMap_smul]; rfl), extendOnPoly_smul]
        rfl }
    (fun x y => by
        obtain ⟨P, hP⟩ := (mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp x).1 x.2
        obtain ⟨Q, hQ⟩ := (mem_adjoin_simple_iff_exists_aeval (p := p) K z hz hzp y).1 y.2
        show extendDerivationFun K D z v hz hzp (x * y) = x • extendDerivationFun K D z v hz hzp y + y • extendDerivationFun K D z v hz hzp x
        rw [extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD (x * y) (P * Q) (by simp [hP, hQ]), extendOnPoly_mul,
          extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD x P hP, extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD y Q hQ,
          Algebra.smul_def, Algebra.smul_def, hP, hQ]
        rfl)

theorem exists_derivation_extension_adjoin (hz : z ∉ K) (hzp : z ^ p ∈ K) (hD : D ⟨z ^ p, hzp⟩ = 0) :
    ∃ D' : Derivation k ((K⟮z⟯).restrictScalars k) Ω,
      (∀ (x : (K⟮z⟯).restrictScalars k) (h : (x : Ω) ∈ K), D' x = D ⟨x, h⟩) ∧
      ∀ x : (K⟮z⟯).restrictScalars k, (x : Ω) = z → D' x = v := by
  refine ⟨extendDerivation K D z v hz hzp hD, fun x h => ?_, fun x h => ?_⟩
  · show extendDerivationFun K D z v hz hzp x = _
    rw [extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD x (C ⟨x, h⟩) (by simp), extendOnPoly_C]
  · show extendDerivationFun K D z v hz hzp x = _
    rw [extendDerivationFun_eq_extendOnPoly K D z v hz hzp hD x X (by simp [h]), extendOnPoly_X]

end
end Desingularization.SemistableReduction.ImmediateExtensions.DerivationExtension
