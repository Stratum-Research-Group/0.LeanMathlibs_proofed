import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.DerivationSimpleExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable (K : IntermediateField k Ω) (D : Derivation k K Ω) (z v : Ω)

noncomputable def SimpleExtension (P : K[X]) : Ω := P.sum fun n c => D c * z ^ n

noncomputable def ExtensionField (P : K[X]) : Ω := SimpleExtension K D z P + aeval z (derivative P) * v

lemma firstOrder_add (P Q : K[X]) : SimpleExtension K D z (P + Q) = SimpleExtension K D z P + SimpleExtension K D z Q := by
  unfold SimpleExtension
  rw [Polynomial.sum_add_index] <;> intros <;> simp [add_mul]

lemma firstOrder_monomial (n : ℕ) (c : K) : SimpleExtension K D z (monomial n c) = D c * z ^ n := by
  unfold SimpleExtension
  exact Polynomial.sum_monomial_index _ _ (by simp)

lemma firstOrder_mul (P Q : K[X]) :
    SimpleExtension K D z (P * Q) = aeval z P * SimpleExtension K D z Q + aeval z Q * SimpleExtension K D z P := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [add_mul, firstOrder_add, h₁, h₂, map_add]; ring
  | monomial m a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ h₁ h₂ => simp only [mul_add, firstOrder_add, h₁, h₂, map_add]; ring
    | monomial n b =>
      rw [monomial_mul_monomial, firstOrder_monomial, firstOrder_monomial, firstOrder_monomial, Derivation.leibniz]
      simp only [aeval_monomial, Algebra.smul_def]
      ring

lemma extensionEval_add (P Q : K[X]) : ExtensionField K D z v (P + Q) = ExtensionField K D z v P + ExtensionField K D z v Q := by
  simp only [ExtensionField, firstOrder_add, map_add]; ring_nf

lemma extensionEval_mul (P Q : K[X]) :
    ExtensionField K D z v (P * Q) = aeval z P * ExtensionField K D z v Q + aeval z Q * ExtensionField K D z v P := by
  simp only [ExtensionField, firstOrder_mul, derivative_mul, map_add, map_mul]; ring

lemma extensionEval_C (c : K) : ExtensionField K D z v (C c) = D c := by
  rw [ExtensionField, ← monomial_zero_left, firstOrder_monomial, monomial_zero_left, derivative_C]; simp

lemma extensionEval_X : ExtensionField K D z v X = v := by
  have : (X : K[X]) = monomial 1 1 := (monomial_one_one_eq_X).symm
  rw [ExtensionField, this, firstOrder_monomial, ← this, derivative_X]; simp

end

section
variable (K : IntermediateField k Ω) (D : Derivation k K Ω) (z v : Ω)

lemma extensionEval_smul (r : k) (P : K[X]) : ExtensionField K D z v (r • P) = r • ExtensionField K D z v P := by
  rw [← algebraMap_smul K r P, smul_eq_C_mul, extensionEval_mul, extensionEval_C, Derivation.map_algebraMap, aeval_C,
    Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  ring

lemma extensionEval_sub (P Q : K[X]) : ExtensionField K D z v (P - Q) = ExtensionField K D z v P - ExtensionField K D z v Q := by
  have := extensionEval_add K D z v (P - Q) Q
  rw [sub_add_cancel] at this
  rw [this]; ring

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

lemma natCast_char_eq_zero : (p : K) = 0 := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  apply Subtype.ext
  simp

lemma minpoly_eq (hz : z ∉ K) (hzp : z ^ p ∈ K) :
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

lemma isAlgebraic (hz : z ∉ K) (hzp : z ^ p ∈ K) : IsAlgebraic K z := by
  refine ⟨X ^ p - C (⟨z ^ p, hzp⟩ : K), X_pow_sub_C_ne_zero hp.out.pos _, ?_⟩
  simp

lemma extensionEval_root (hz : z ∉ K) (hzp : z ^ p ∈ K) (hD : D ⟨z ^ p, hzp⟩ = 0) (R : K[X])
    (hR : aeval z R = 0) : ExtensionField K D z v R = 0 := by
  obtain ⟨Q, rfl⟩ := minpoly.dvd K z hR
  rw [← minpoly_eq K z hz hzp, extensionEval_mul]
  have h0 : aeval z (X ^ p - C (⟨z ^ p, hzp⟩ : K) : K[X]) = 0 := by simp
  have h1 : ExtensionField K D z v (X ^ p - C (⟨z ^ p, hzp⟩ : K) : K[X]) = 0 := by
    have : (X ^ p - C (⟨z ^ p, hzp⟩ : K) : K[X]) = monomial p 1 + monomial 0 (-⟨z ^ p, hzp⟩) := by
      rw [sub_eq_add_neg, ← C_neg, X_pow_eq_monomial, ← monomial_zero_left]
    rw [ExtensionField, this, firstOrder_add, firstOrder_monomial, firstOrder_monomial, ← this, derivative_sub, derivative_X_pow,
      derivative_C, natCast_char_eq_zero K (p := p)]
    simp [hD]
  rw [h0, h1]; ring

lemma mem_adjoin_iff (hz : z ∉ K) (hzp : z ^ p ∈ K) (x : Ω) :
    x ∈ K⟮z⟯ ↔ ∃ P : K[X], aeval z P = x := by
  rw [← IntermediateField.mem_toSubalgebra,
    adjoin_simple_toSubalgebra_of_isAlgebraic (isAlgebraic (p := p) K z hz hzp),
    Algebra.adjoin_singleton_eq_range_aeval]
  simp [AlgHom.mem_range]

end

section
variable (K : IntermediateField k Ω) (D : Derivation k K Ω) (z v : Ω)
variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

noncomputable def derivationFun (hz : z ∉ K) (hzp : z ^ p ∈ K) (x : (K⟮z⟯).restrictScalars k) : Ω :=
  ExtensionField K D z v (Classical.choose ((mem_adjoin_iff (p := p) K z hz hzp x).1 x.2))

lemma derivation_eq (hz : z ∉ K) (hzp : z ^ p ∈ K) (hD : D ⟨z ^ p, hzp⟩ = 0)
    (x : (K⟮z⟯).restrictScalars k) (P : K[X]) (hx : aeval z P = x) :
    derivationFun K D z v hz hzp x = ExtensionField K D z v P := by
  have hQ := Classical.choose_spec ((mem_adjoin_iff (p := p) K z hz hzp x).1 x.2)
  unfold derivationFun
  have h0 := extensionEval_root K D z v hz hzp hD (Classical.choose ((mem_adjoin_iff (p := p) K z hz hzp x).1 x.2) - P)
    (by rw [map_sub, hQ, hx, sub_self])
  rw [extensionEval_sub] at h0
  exact sub_eq_zero.1 h0

noncomputable def derivationExtension (hz : z ∉ K) (hzp : z ^ p ∈ K) (hD : D ⟨z ^ p, hzp⟩ = 0) :
    Derivation k ((K⟮z⟯).restrictScalars k) Ω :=
  Derivation.mk'
    { toFun := derivationFun K D z v hz hzp
      map_add' := fun x y => by
        obtain ⟨P, hP⟩ := (mem_adjoin_iff (p := p) K z hz hzp x).1 x.2
        obtain ⟨Q, hQ⟩ := (mem_adjoin_iff (p := p) K z hz hzp y).1 y.2
        rw [derivation_eq K D z v hz hzp hD x P hP, derivation_eq K D z v hz hzp hD y Q hQ,
          derivation_eq K D z v hz hzp hD (x + y) (P + Q) (by simp [hP, hQ]), extensionEval_add]
      map_smul' := fun r x => by
        obtain ⟨P, hP⟩ := (mem_adjoin_iff (p := p) K z hz hzp x).1 x.2
        rw [derivation_eq K D z v hz hzp hD x P hP,
          derivation_eq K D z v hz hzp hD (r • x) (r • P) (by rw [← algebraMap_smul K r P, map_smul, hP, algebraMap_smul]; rfl), extensionEval_smul]
        rfl }
    (fun x y => by
        obtain ⟨P, hP⟩ := (mem_adjoin_iff (p := p) K z hz hzp x).1 x.2
        obtain ⟨Q, hQ⟩ := (mem_adjoin_iff (p := p) K z hz hzp y).1 y.2
        show derivationFun K D z v hz hzp (x * y) = x • derivationFun K D z v hz hzp y + y • derivationFun K D z v hz hzp x
        rw [derivation_eq K D z v hz hzp hD (x * y) (P * Q) (by simp [hP, hQ]), extensionEval_mul,
          derivation_eq K D z v hz hzp hD x P hP, derivation_eq K D z v hz hzp hD y Q hQ,
          Algebra.smul_def, Algebra.smul_def, hP, hQ]
        rfl)

theorem exists_extension (hz : z ∉ K) (hzp : z ^ p ∈ K) (hD : D ⟨z ^ p, hzp⟩ = 0) :
    ∃ D' : Derivation k ((K⟮z⟯).restrictScalars k) Ω,
      (∀ (x : (K⟮z⟯).restrictScalars k) (h : (x : Ω) ∈ K), D' x = D ⟨x, h⟩) ∧
      ∀ x : (K⟮z⟯).restrictScalars k, (x : Ω) = z → D' x = v := by
  refine ⟨derivationExtension K D z v hz hzp hD, fun x h => ?_, fun x h => ?_⟩
  · show derivationFun K D z v hz hzp x = _
    rw [derivation_eq K D z v hz hzp hD x (C ⟨x, h⟩) (by simp), extensionEval_C]
  · show derivationFun K D z v hz hzp x = _
    rw [derivation_eq K D z v hz hzp hD x X (by simp [h]), extensionEval_X]

end
end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.DerivationSimpleExtension
