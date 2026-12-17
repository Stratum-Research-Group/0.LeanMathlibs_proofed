import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LeadingTermPreservation
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LetterComposition
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

universe u
variable {F : Type u} [NormedField F] [IsUltrametricDist F]
variable {R : Type u} [CommRing R] {n b : ℕ}

noncomputable def evalSymbols (R : Type u) [CommRing R] : MvPolynomial R ℤ →+* R :=
  eval₂Hom (Int.castRingHom R) id

theorem evalSymbols_surjective : Function.Surjective (evalSymbols R) := fun c => ⟨X c, by simp [evalSymbols]⟩

noncomputable def symbolResidue (σB : Fin b → Fin n) :
    MvPolynomial (Fin b) (MvPolynomial R ℤ) →+* MvPolynomial (Fin n) R :=
  eval₂Hom (C.comp (evalSymbols R)) (fun i => X (σB i))

noncomputable def symbolEval (σB : Fin b → Fin n) (h : R → (MvPolynomial (Fin n) R →+* F) → F)
    (π : MvPolynomial (Fin n) R →+* F) : MvPolynomial (Fin b) (MvPolynomial R ℤ) →+* F :=
  eval₂Hom (eval₂Hom (Int.castRingHom F) (fun c => h c π)) (fun i => π (X (σB i)))

theorem symbolResidue_eq_rename_comp_map (σB : Fin b → Fin n) :
    symbolResidue (R := R) σB = (rename σB : MvPolynomial (Fin b) R →ₐ[R] _).toRingHom.comp (map (evalSymbols R)) := by
  apply MvPolynomial.ringHom_ext
  · intro q; simp [symbolResidue]
  · intro i; simp [symbolResidue]

theorem eval₂_symbolResidue_mk_rename {m : ℕ} (I : Ideal (MvPolynomial (Fin n) R)) (σB : Fin b → Fin n)
    (y₀ : Fin m → MvPolynomial (Fin b) R) (Q : MvPolynomial (Fin m) (MvPolynomial (Fin b) (MvPolynomial R ℤ))) :
    eval₂ ((Ideal.Quotient.mk I).comp (symbolResidue σB)) (fun l => Ideal.Quotient.mk I (rename σB (y₀ l))) Q =
      Ideal.Quotient.mk I (rename σB (aeval y₀ (map (map (evalSymbols R)) Q))) := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    rw [eval₂_C, map_C, aeval_C, RingHom.comp_apply, symbolResidue_eq_rename_comp_map]
    rfl
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p l hp => simp only [eval₂_mul, eval₂_X, map_mul, map_X, aeval_X, hp]

theorem isHenselianFunctionWithResidue_intCast [CompleteSpace F] (I : Ideal (MvPolynomial (Fin n) R)) (z : ℤ)
    (a0 : MvPolynomial (Fin n) R) (ha : Ideal.Quotient.mk I a0 = Int.castRingHom _ z) :
    IsHenselianFunctionWithResidue I (fun π => Int.castRingHom F z) a0 := by
  refine isHenselianFunctionWithResidue_of_sub_mem (isHenselianFunctionWithResidue_congr (isHenselianFunctionWithResidue_apply (z : MvPolynomial (Fin n) R)) fun π _ => ?_) ?_
  · simp
  · refine Ideal.Quotient.eq.1 ?_
    rw [ha]; simp

theorem isHenselianFunctionWithResidue_eval₂Hom_symbols [CompleteSpace F] (I : Ideal (MvPolynomial (Fin n) R))
    (h : R → (MvPolynomial (Fin n) R →+* F) → F) (hh : ∀ c, IsHenselianFunctionWithResidue I (h c) (C c))
    (q : MvPolynomial R ℤ) (a0 : MvPolynomial (Fin n) R)
    (ha : Ideal.Quotient.mk I a0 = ((Ideal.Quotient.mk I).comp (C.comp (evalSymbols R))) q) :
    IsHenselianFunctionWithResidue I (fun π => eval₂Hom (Int.castRingHom F) (fun c => h c π) q) a0 := by
  induction q using MvPolynomial.induction_on generalizing a0 with
  | C z =>
    simp only [coe_eval₂Hom, eval₂_C]
    exact isHenselianFunctionWithResidue_intCast I z a0 (by rw [ha]; simp [evalSymbols])
  | add p q hp hq =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (((Ideal.Quotient.mk I).comp (C.comp (evalSymbols R))) p)
    obtain ⟨a₂, h₂⟩ := Ideal.Quotient.mk_surjective (((Ideal.Quotient.mk I).comp (C.comp (evalSymbols R))) q)
    have := isHenselianFunctionWithResidue_add (hp a₁ h₁) (hq a₂ h₂)
    simp only [map_add]
    refine isHenselianFunctionWithResidue_of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_add, h₁, h₂, ha, map_add]
  | mul_X p c hp =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (((Ideal.Quotient.mk I).comp (C.comp (evalSymbols R))) p)
    have := isHenselianFunctionWithResidue_mul (hp a₁ h₁) (hh c)
    simp only [map_mul, coe_eval₂Hom, eval₂_X]
    refine isHenselianFunctionWithResidue_of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_mul, h₁, ha, map_mul]
    simp [evalSymbols]

theorem isHenselianFunctionWithResidue_symbolEval [CompleteSpace F] (I : Ideal (MvPolynomial (Fin n) R)) (σB : Fin b → Fin n)
    (h : R → (MvPolynomial (Fin n) R →+* F) → F) (hh : ∀ c, IsHenselianFunctionWithResidue I (h c) (C c))
    (b0 : MvPolynomial (Fin b) (MvPolynomial R ℤ)) (a0 : MvPolynomial (Fin n) R)
    (ha : Ideal.Quotient.mk I a0 = ((Ideal.Quotient.mk I).comp (symbolResidue σB)) b0) :
    IsHenselianFunctionWithResidue I (fun π => symbolEval σB h π b0) a0 := by
  refine isHenselianFunctionWithResidue_eval₂ (fun π => eval₂Hom (Int.castRingHom F) (fun c => h c π))
    ((Ideal.Quotient.mk I).comp (C.comp (evalSymbols R))) (fun q a0 ha => isHenselianFunctionWithResidue_eval₂Hom_symbols I h hh q a0 ha)
    (fun π i => π (X (σB i))) (fun i => X (σB i)) (fun _ => isHenselianFunctionWithResidue_apply _) b0 a0 ?_
  rw [ha, RingHom.comp_apply, symbolResidue, coe_eval₂Hom, eval₂_comp_left]
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LetterComposition
