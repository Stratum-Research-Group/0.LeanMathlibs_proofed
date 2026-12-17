import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SeparableRelations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CotangentSpaceRank

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
open MvPolynomial

variable {k σ : Type*} [Field k] [DecidableEq σ]

theorem pderiv_mem_of_mem_sq (q : Ideal (MvPolynomial σ k)) (s : σ) {x : MvPolynomial σ k} (hx : x ∈ q ^ 2) :
    pderiv s x ∈ q := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [pderiv_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_right _ _ ha)
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb

def relationVariables {c d : ℕ} (h : σ ≃ Fin c ⊕ Fin d) (i : Fin c) : Option (Fin d) → σ :=
  fun o => Option.elim o (h.symm (Sum.inl i)) (fun j => h.symm (Sum.inr j))

theorem relationVariables_injective {c d : ℕ} (h : σ ≃ Fin c ⊕ Fin d) (i : Fin c) : Function.Injective (relationVariables h i) := by
  rintro (_ | a) (_ | b) e <;> simp [relationVariables] at e ⊢ <;> exact e

theorem pderiv_rename_relationVariables_of_ne {c d : ℕ} (h : σ ≃ Fin c ⊕ Fin d) {i l : Fin c} (hil : i ≠ l)
    (P : MvPolynomial (Option (Fin d)) k) : pderiv (h.symm (Sum.inl i)) (rename (relationVariables h l) P) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename (relationVariables h l) P hm)
  cases o with
  | none => simp [relationVariables] at ho; exact hil ho.symm
  | some j => simp [relationVariables] at ho

theorem pderiv_rename_relationVariables_self {c d : ℕ} (h : σ ≃ Fin c ⊕ Fin d) (i : Fin c)
    (P : MvPolynomial (Option (Fin d)) k) :
    pderiv (h.symm (Sum.inl i)) (rename (relationVariables h i) P) = rename (relationVariables h i) (pderiv none P) :=
  pderiv_rename (relationVariables_injective h i) none P

theorem rename_relationVariables_eq_aeval {c d : ℕ} (h : σ ≃ Fin c ⊕ Fin d) (i : Fin c) (P : MvPolynomial (Option (Fin d)) k) :
    rename (relationVariables h i) P = aeval (fun o => Option.elim o (X (h.symm (Sum.inl i)))
      (fun j => (X (h.symm (Sum.inr j)) : MvPolynomial σ k))) P := by
  have e : (fun o => Option.elim o (X (h.symm (Sum.inl i)))
      (fun j => (X (h.symm (Sum.inr j)) : MvPolynomial σ k))) = X ∘ relationVariables h i := by
    funext o
    cases o <;> rfl
  rw [e, ← aeval_rename, aeval_X_left_apply]

theorem map_aeval_option_elim {d : ℕ} {L : Type*} [CommRing L] [Algebra k L] (φ : MvPolynomial σ k →ₐ[k] L)
    (G : MvPolynomial σ k) (W : Fin d → MvPolynomial σ k) (P : MvPolynomial (Option (Fin d)) k) :
    φ (aeval (fun o => Option.elim o G W) P) = aeval (fun o => Option.elim o (φ G) (fun j => φ (W j))) P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have e : (fun o => φ (Option.elim o G W)) = fun o => Option.elim o (φ G) (fun j => φ (W j)) := by
    funext o
    cases o <;> rfl
  rw [e]

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
