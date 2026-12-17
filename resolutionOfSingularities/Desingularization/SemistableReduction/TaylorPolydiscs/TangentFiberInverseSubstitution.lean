import Desingularization.SemistableReduction.TaylorPolydiscs.TangentFiberIntegralInverse
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers

section
variable {τ : Type} {R : Type u} [CommRing R]

lemma coeff_single_one_mul (f g : MvPowerSeries τ R) (m : τ) :
    coeff (Finsupp.single m 1) (f * g) = constantCoeff f * coeff (Finsupp.single m 1) g +
      coeff (Finsupp.single m 1) f * constantCoeff g := by
  classical
  set cf := constantCoeff f
  set cg := constantCoeff g
  have h1 : IsOrderAtLeast 1 (f - C cf) := isOrderAtLeast_one_iff.2 (by simp [cf])
  have h2 : IsOrderAtLeast 1 (g - C cg) := isOrderAtLeast_one_iff.2 (by simp [cg])
  have e : f * g = C cf * C cg + C cf * (g - C cg) + C cg * (f - C cf) +
      (f - C cf) * (g - C cg) := by ring
  have hs : Finsupp.single m 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  rw [e, map_add, map_add, map_add, (h1.mul h2) _ (by simp)]
  simp only [coeff_C_mul, map_sub, coeff_C, if_neg hs]
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma coeff_single_one_subst {a : σ → MvPowerSeries τ R} (ha : ∀ i, IsOrderAtLeast 1 (a i))
    (f : MvPowerSeries σ R) (b : τ) :
    coeff (Finsupp.single b 1) (subst a f) =
      ∑ c, coeff (Finsupp.single c 1) f * coeff (Finsupp.single b 1) (a c) := by
  classical
  set f₂ := f - C (constantCoeff f) - ∑ c, coeff (Finsupp.single c 1) f • X c with hf₂
  have hf : f = ∑ c, coeff (Finsupp.single c 1) f • X c + (C (constantCoeff f) + f₂) := by
    rw [hf₂]; ring
  have h2 : IsOrderAtLeast 2 f₂ := by
    intro J hJ
    by_cases hJ0 : J = 0
    · subst hJ0
      simp [hf₂, coeff_zero_eq_constantCoeff_apply, map_sum]
    · obtain ⟨l, rfl⟩ := exists_eq_single_of_degree_eq_one J (by
        have := (Finsupp.degree_eq_zero_iff J).not.2 hJ0; omega)
      have hs : Finsupp.single l 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
      simp only [hf₂, map_sub, map_sum, coeff_smul, coeff_X, coeff_C, if_neg hs]
      rw [Finset.sum_eq_single l]
      · simp
      · intro b _ hb
        rw [if_neg]; · simp
        intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
      · simp
  have hs := hasSubst_of_isOrderAtLeast_one ha
  have hb : Finsupp.single b 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  conv_lhs => rw [hf]
  rw [subst_sum_smul_X_add ha, map_add, map_sum, subst_add hs, subst_C, map_add, coeff_C, if_neg hb,
    isOrderAtLeast_subst ha f₂ h2 _ (by simp), add_zero, add_zero]
  simp only [coeff_smul]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P]

lemma jacobianAtOrigin_subst (F a : σ → MvPowerSeries σ P) (ha : ∀ i, IsOrderAtLeast 1 (a i)) :
    Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun i => subst a (F i)) = Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin F * Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin a := by
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  exact coeff_single_one_subst ha _ _

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

theorem subst_formalInverse_eq_X {E : σ → MvPowerSeries σ R} {A B : Matrix σ σ R}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) (m : σ) : subst E (formalInverse E A B m) = X m := by
  obtain ⟨hG1, hGl, hGr⟩ := formalInverse_spec hE0 hE1 hAB
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  obtain ⟨hG'1, -, hG'r⟩ := formalInverse_spec (E := formalInverse E A B) (fun i => isOrderAtLeast_one_iff.1 (hG1 i)) hGl hBA
  have hE : ∀ s, formalInverse (formalInverse E A B) B A s = E s := by
    intro s
    have e1 := subst_comp_subst_apply (hasSubst_of_isOrderAtLeast_one hG1) (hasSubst_of_isOrderAtLeast_one hG'1) (E s)
    rw [hGr, subst_X (hasSubst_of_isOrderAtLeast_one hG'1)] at e1
    rw [e1]
    have : (fun t => subst (formalInverse (formalInverse E A B) B A) (formalInverse E A B t)) = X := funext hG'r
    rw [this, subst_self, id]
  have : E = formalInverse (formalInverse E A B) B A := funext fun s => (hE s).symm
  exact (congrArg (fun a => subst a (formalInverse E A B m)) this).trans (hG'r m)

theorem eq_X_of_subst_eq_self {E : σ → MvPowerSeries σ R} {A B : Matrix σ σ R}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) {ρ : σ → MvPowerSeries σ R} (hρ : ∀ i, IsOrderAtLeast 1 (ρ i))
    (h : ∀ m, subst ρ (E m) = E m) : ρ = X := by
  obtain ⟨hG1, -, -⟩ := formalInverse_spec hE0 hE1 hAB
  have hE' : ∀ i, IsOrderAtLeast 1 (E i) := fun i => isOrderAtLeast_one_iff.2 (hE0 i)
  funext s
  have e1 := subst_comp_subst_apply (hasSubst_of_isOrderAtLeast_one hE') (hasSubst_of_isOrderAtLeast_one hρ) (formalInverse E A B s)
  rw [subst_formalInverse_eq_X hE0 hE1 hAB, subst_X (hasSubst_of_isOrderAtLeast_one hρ)] at e1
  rw [e1, funext h, subst_formalInverse_eq_X hE0 hE1 hAB]

theorem exists_subst_eq {τ : Type} {E : σ → MvPowerSeries σ R} {A B : Matrix σ σ R}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) {Y : σ → MvPowerSeries τ R} (hY : ∀ i, IsOrderAtLeast 1 (Y i)) :
    ∃ ρ : σ → MvPowerSeries τ R, (∀ i, IsOrderAtLeast 1 (ρ i)) ∧ ∀ m, subst ρ (E m) = Y m := by
  obtain ⟨hG1, -, hGr⟩ := formalInverse_spec hE0 hE1 hAB
  refine ⟨fun s => subst Y (formalInverse E A B s), fun s => isOrderAtLeast_subst hY _ (hG1 s), fun m => ?_⟩
  rw [← subst_comp_subst_apply (hasSubst_of_isOrderAtLeast_one hG1) (hasSubst_of_isOrderAtLeast_one hY), hGr,
    subst_X (hasSubst_of_isOrderAtLeast_one hY)]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers
