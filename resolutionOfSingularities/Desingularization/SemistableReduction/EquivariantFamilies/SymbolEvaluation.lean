import Desingularization.SemistableReduction.EquivariantFamilies.ClassPreservingActions
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.LetterComposition
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.HenselianFunctions.IsHenselianFunction

universe u
variable {F : Type u} [NormedField F] [IsUltrametricDist F]
variable {R : Type u} [CommRing R] {n b : ℕ}

noncomputable def symbolEval (R : Type u) [CommRing R] : MvPolynomial R ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) id

theorem symbolEval_surjective : Function.Surjective (symbolEval R) := fun c => ⟨X c, by simp [symbolEval]⟩

noncomputable def symbolResidueHom (σB : Fin b → Fin n) :
    MvPolynomial (Fin b) (MvPolynomial R ℤ) →+* MvPolynomial (Fin n) R :=
  eval₂Hom (C.comp (symbolEval R)) (fun i => X (σB i))

noncomputable def evalSymbols (σB : Fin b → Fin n) (h : R → (MvPolynomial (Fin n) R →+* F) → F)
    (π : MvPolynomial (Fin n) R →+* F) : MvPolynomial (Fin b) (MvPolynomial R ℤ) →+* F :=
  eval₂Hom (eval₂Hom (Int.castRingHom F) (fun c => h c π)) (fun i => π (X (σB i)))

theorem symbolResidueHom_eq_rename_comp_map (σB : Fin b → Fin n) :
    symbolResidueHom (R := R) σB = (rename σB : MvPolynomial (Fin b) R →ₐ[R] _).toRingHom.comp (map (symbolEval R)) := by
  apply MvPolynomial.ringHom_ext
  · intro q; simp [symbolResidueHom]
  · intro i; simp [symbolResidueHom]

theorem eval₂_symbolResidueHom_mk_rename {m : ℕ} (I : Ideal (MvPolynomial (Fin n) R)) (σB : Fin b → Fin n)
    (y₀ : Fin m → MvPolynomial (Fin b) R) (Q : MvPolynomial (Fin m) (MvPolynomial (Fin b) (MvPolynomial R ℤ))) :
    eval₂ ((Ideal.Quotient.mk I).comp (symbolResidueHom σB)) (fun l => Ideal.Quotient.mk I (rename σB (y₀ l))) Q =
      Ideal.Quotient.mk I (rename σB (aeval y₀ (map (map (symbolEval R)) Q))) := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    rw [eval₂_C, map_C, aeval_C, RingHom.comp_apply, symbolResidueHom_eq_rename_comp_map]
    rfl
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p l hp => simp only [eval₂_mul, eval₂_X, map_mul, map_X, aeval_X, hp]

theorem isHenselianFunctionWithResidue_intCast [CompleteSpace F] (I : Ideal (MvPolynomial (Fin n) R)) (z : ℤ)
    (a0 : MvPolynomial (Fin n) R) (ha : Ideal.Quotient.mk I a0 = Int.castRingHom _ z) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => Int.castRingHom F z) a0 := by
  refine Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (z : MvPolynomial (Fin n) R)) fun π _ => ?_) ?_
  · simp
  · refine Ideal.Quotient.eq.1 ?_
    rw [ha]; simp

theorem isHenselianFunctionWithResidue_eval₂Hom_symbols [CompleteSpace F] (I : Ideal (MvPolynomial (Fin n) R))
    (h : R → (MvPolynomial (Fin n) R →+* F) → F) (hh : ∀ c, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (h c) (C c))
    (q : MvPolynomial R ℤ) (a0 : MvPolynomial (Fin n) R)
    (ha : Ideal.Quotient.mk I a0 = ((Ideal.Quotient.mk I).comp (C.comp (symbolEval R))) q) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => eval₂Hom (Int.castRingHom F) (fun c => h c π) q) a0 := by
  induction q using MvPolynomial.induction_on generalizing a0 with
  | C z =>
    simp only [coe_eval₂Hom, eval₂_C]
    exact isHenselianFunctionWithResidue_intCast I z a0 (by rw [ha]; simp [symbolEval])
  | add p q hp hq =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (((Ideal.Quotient.mk I).comp (C.comp (symbolEval R))) p)
    obtain ⟨a₂, h₂⟩ := Ideal.Quotient.mk_surjective (((Ideal.Quotient.mk I).comp (C.comp (symbolEval R))) q)
    have := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add (hp a₁ h₁) (hq a₂ h₂)
    simp only [map_add]
    refine Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_add, h₁, h₂, ha, map_add]
  | mul_X p c hp =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (((Ideal.Quotient.mk I).comp (C.comp (symbolEval R))) p)
    have := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul (hp a₁ h₁) (hh c)
    simp only [map_mul, coe_eval₂Hom, eval₂_X]
    refine Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_mul, h₁, ha, map_mul]
    simp [symbolEval]

theorem isHenselianFunctionWithResidue_evalSymbols [CompleteSpace F] (I : Ideal (MvPolynomial (Fin n) R)) (σB : Fin b → Fin n)
    (h : R → (MvPolynomial (Fin n) R →+* F) → F) (hh : ∀ c, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (h c) (C c))
    (b0 : MvPolynomial (Fin b) (MvPolynomial R ℤ)) (a0 : MvPolynomial (Fin n) R)
    (ha : Ideal.Quotient.mk I a0 = ((Ideal.Quotient.mk I).comp (symbolResidueHom σB)) b0) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => evalSymbols σB h π b0) a0 := by
  refine Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_eval₂ (fun π => eval₂Hom (Int.castRingHom F) (fun c => h c π))
    ((Ideal.Quotient.mk I).comp (C.comp (symbolEval R))) (fun q a0 ha => isHenselianFunctionWithResidue_eval₂Hom_symbols I h hh q a0 ha)
    (fun π i => π (X (σB i))) (fun i => X (σB i)) (fun _ => Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _) b0 a0 ?_
  rw [ha, RingHom.comp_apply, symbolResidueHom, coe_eval₂Hom, eval₂_comp_left]
  rfl

end Desingularization.SemistableReduction.EquivariantActions.LetterComposition
