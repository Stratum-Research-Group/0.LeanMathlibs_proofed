import Desingularization.SemistableReduction.EquivariantFamilies.ShiftActionLaw
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

universe u

variable {A : Type u} [CommRing A] {I : Ideal A}

theorem eval₂_eval₂_X {B : Type*} [CommRing B] (f : A →+* B) (y : Fin 1 → B) (p : Polynomial A) :
    MvPolynomial.eval₂ f y (Polynomial.eval₂ (C : A →+* MvPolynomial (Fin 1) A) (X 0) p) =
      Polynomial.eval₂ f (y 0) p := by
  have := Polynomial.hom_eval₂ p (C : A →+* MvPolynomial (Fin 1) A) (eval₂Hom f y) (X 0)
  rw [coe_eval₂Hom] at this
  rw [this]
  congr 1
  · ext a; simp
  · simp

theorem pderiv_eval₂_X (p : Polynomial A) :
    pderiv 0 (Polynomial.eval₂ (C : A →+* MvPolynomial (Fin 1) A) (X 0) p) =
      Polynomial.eval₂ (C : A →+* MvPolynomial (Fin 1) A) (X 0) (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.derivative_monomial, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial]
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, Derivation.leibniz_pow, pderiv_X_self]
    cases n with
    | zero => simp
    | succ n => simp [nsmul_eq_mul, smul_eq_mul]; ring

noncomputable def singleEquationPresentation (Gp : Polynomial A) (y₀ : A) (h1 : Gp.eval y₀ ∈ I)
    (h2 : ∃ c : A, c * (Polynomial.derivative Gp).eval y₀ - 1 ∈ I) : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I where
  m := 1
  G := fun _ => Polynomial.eval₂ (C : A →+* MvPolynomial (Fin 1) A) (X 0) Gp
  y₀ := fun _ => y₀
  hG := fun _ => by
    rw [aeval_def, eval₂_eval₂_X]
    simpa [Polynomial.eval₂_id] using h1
  hJ := by
    obtain ⟨c, hc⟩ := h2
    refine ⟨c, ?_⟩
    rw [Matrix.det_unique]
    simp only [Desingularization.HenselianFunctions.jacobian]
    rw [show (default : Fin 1) = 0 from rfl, pderiv_eval₂_X, aeval_def, eval₂_eval₂_X]
    simpa [Polynomial.eval₂_id] using hc

variable {F : Type u} [NormedField F]

theorem isHenselSolution_singleEquationPresentation_iff {Gp : Polynomial A} {y₀ : A} {h1 h2} (π : A →+* F) (y : Fin 1 → F) :
    (singleEquationPresentation (I := I) Gp y₀ h1 h2).IsHenselSolution π y ↔
      (Gp.map π).eval (y 0) = 0 ∧ ‖y 0 - π y₀‖ < 1 := by
  simp only [Desingularization.HenselianFunctions.SquareSystemWithApproxRoot.IsHenselSolution, singleEquationPresentation]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨?_, h' 0⟩
    rw [Polynomial.eval_map, ← eval₂_eval₂_X]
    exact h 0
  · rintro ⟨h, h'⟩
    refine ⟨fun i => ?_, fun i => by rw [Subsingleton.elim i 0]; exact h'⟩
    rw [eval₂_eval₂_X, ← Polynomial.eval_map]
    exact h

open Classical in
noncomputable def rootOfPoint (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (i : Fin p.m) (π : A →+* F) : F :=
  if h : ∃ y, p.IsHenselSolution π y then (Classical.choose h) i else 0

theorem rootOfPoint_eq {Gp : Polynomial A} {y₀ : A} {h1 h2} (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution A F I) (π : A →+* F)
    (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (z : F) (hz : (Gp.map π).eval z = 0) (hz' : ‖z - π y₀‖ < 1) :
    rootOfPoint (singleEquationPresentation (I := I) Gp y₀ h1 h2) ⟨0, Nat.zero_lt_one⟩ π = z := by
  have hs : (singleEquationPresentation (I := I) Gp y₀ h1 h2).IsHenselSolution π (fun _ => z) :=
    (isHenselSolution_singleEquationPresentation_iff π _).2 ⟨hz, hz'⟩
  have hex : ∃ y, (singleEquationPresentation (I := I) Gp y₀ h1 h2).IsHenselSolution π y := ⟨_, hs⟩
  unfold rootOfPoint
  rw [dif_pos hex]
  obtain ⟨y, -, hy⟩ := hS (singleEquationPresentation (I := I) Gp y₀ h1 h2) π hπ
  have e := (hy _ (Classical.choose_spec hex)).trans (hy _ hs).symm
  rw [e]

theorem isHenselianFunctionWithResidue_rootOfPoint {Gp : Polynomial A} {y₀ : A} {h1 h2} (hS : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution A F I) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (rootOfPoint (F := F) (singleEquationPresentation (I := I) Gp y₀ h1 h2) ⟨0, Nat.zero_lt_one⟩) y₀ := by
  refine ⟨singleEquationPresentation (I := I) Gp y₀ h1 h2, X ⟨0, Nat.zero_lt_one⟩,
    by rw [aeval_X]; exact (show y₀ - y₀ ∈ I by rw [sub_self]; exact I.zero_mem),
    fun π hπ y hy => ?_⟩
  have e : y = fun _ => y ⟨0, Nat.zero_lt_one⟩ :=
    funext fun i => congrArg y (Fin.ext (Nat.lt_one_iff.1 i.2))
  rw [e] at hy
  have h' := (isHenselSolution_singleEquationPresentation_iff (I := I) π (fun _ => y ⟨0, Nat.zero_lt_one⟩)).1 hy
  rw [rootOfPoint_eq hS π hπ _ h'.1 h'.2, eval₂_X]

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
