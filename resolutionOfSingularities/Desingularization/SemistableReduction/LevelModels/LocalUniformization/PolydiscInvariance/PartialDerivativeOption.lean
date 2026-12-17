import Mathlib

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart

open MvPolynomial

universe u v

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A] {d : ℕ}

theorem aeval_optionElim_eq_eval_optionEquivLeft (f : A) (W : Fin d → A) (q : MvPolynomial (Option (Fin d)) k) :
    aeval (fun o => Option.elim o f W) q =
      ((optionEquivLeft k (Fin d) q).map (aeval W).toRingHom).eval f := by
  rw [Polynomial.eval_map]
  have h : (aeval (fun o => Option.elim o f W)).toRingHom =
      (Polynomial.eval₂RingHom (aeval W).toRingHom f).comp
        (optionEquivLeft k (Fin d)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [optionEquivLeft_C]
    · intro i
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun h q

theorem optionEquivLeft_pderiv_none (q : MvPolynomial (Option (Fin d)) k) :
    optionEquivLeft k (Fin d) (pderiv none q) =
      Polynomial.derivative (optionEquivLeft k (Fin d) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, ← hp]
    cases n with
    | none => simp [optionEquivLeft_X_none, add_comm, mul_comm]
    | some i => simp [optionEquivLeft_X_some, mul_comm]

theorem aeval_optionElim_pderiv_none (f : A) (W : Fin d → A) (q : MvPolynomial (Option (Fin d)) k) :
    aeval (fun o => Option.elim o f W) (pderiv none q) =
      (Polynomial.derivative ((optionEquivLeft k (Fin d) q).map (aeval W).toRingHom)).eval f := by
  rw [aeval_optionElim_eq_eval_optionEquivLeft, optionEquivLeft_pderiv_none, Polynomial.derivative_map]

theorem aeval_optionElim_rename_finSuccEquiv (f : A) (W : Fin d → A) (p : MvPolynomial (Fin (d + 1)) k) :
    aeval (fun o => Option.elim o f W) (rename (_root_.finSuccEquiv d) p) =
      aeval (Fin.cons f W) p := by
  rw [aeval_rename]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
