import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoeffBoundOfEvalBound
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots

variable {Kf : Type*} [Field Kf] {v : AbsoluteValue Kf ℝ}

theorem coeffsBounded_of_eval_le (hna : IsNonarchimedean v)
    (hdense : ∀ r : ℝ, 0 < r → r < 1 → ∃ y : Kf, v y = r) :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) Kf) {C : ℝ}, 0 ≤ C →
      (∀ m : Fin n → Kf, (∀ i, v (m i) < 1) → v (MvPolynomial.eval m P) ≤ C) → CoeffsBounded v C P := by
  intro n
  induction n with
  | zero =>
    intro P C hC h β
    have hβ : β = 0 := Subsingleton.elim _ _
    subst hβ
    have e : P.coeff 0 = MvPolynomial.eval (Fin.elim0 : Fin 0 → Kf) P := by
      conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty P]
      simp
    rw [e]; exact h _ (fun i => Fin.elim0 i)
  | succ n ih =>
    intro P C hC h β
    set Q := MvPolynomial.finSuccEquiv Kf n P
    have hk : ∀ k, CoeffsBounded v C (Q.coeff k) := by
      intro k
      apply ih _ hC
      intro m' hm'
      have h1 : ∀ y : Kf, v y < 1 → v ((Q.map (MvPolynomial.eval m')).eval y) ≤ C := by
        intro y hy
        rw [← MvPolynomial.eval_eq_eval_mv_eval']
        apply h
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hy
        · simpa using hm' j
      have := apply_coeff_le_of_eval_le hna hdense _ hC h1 k
      rwa [Polynomial.coeff_map] at this
    have e : P.coeff β = (Q.coeff (β 0)).coeff (Finsupp.tail β) := by
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
    rw [e]; exact hk _ _

theorem coeffsBounded_of_eval_add_le (hna : IsNonarchimedean v)
    (hdense : ∀ r : ℝ, 0 < r → r < 1 → ∃ y : Kf, v y = r) {n : ℕ} (P : MvPolynomial (Fin n) Kf) {C : ℝ}
    (hC : 0 ≤ C) (t0 : Fin n → Kf) (ht0 : ∀ i, v (t0 i) ≤ 1)
    (h : ∀ m : Fin n → Kf, (∀ i, v (m i) < 1) → v (MvPolynomial.eval (fun i => t0 i + m i) P) ≤ C) :
    CoeffsBounded v C P := by
  set Q := MvPolynomial.aeval (fun i => MvPolynomial.C (t0 i) + MvPolynomial.X i) P
  have hQ : CoeffsBounded v C Q := by
    apply coeffsBounded_of_eval_le hna hdense n Q hC
    intro m hm
    have h1 : (MvPolynomial.aeval m) Q = (MvPolynomial.aeval (fun i => t0 i + m i)) P := by
      simp only [Q]; rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; congr 2; funext i; simp
    have e : MvPolynomial.eval m Q = MvPolynomial.eval (fun i => t0 i + m i) P := by
      simpa [MvPolynomial.coe_aeval_eq_eval] using h1
    rw [e]; exact h m hm
  have hP : P = MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (t0 i)) Q := by
    show P = (MvPolynomial.aeval _) ((MvPolynomial.aeval _) P)
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have : (fun i => (MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (t0 i)))
        (MvPolynomial.C (t0 i) + MvPolynomial.X i)) = (MvPolynomial.X : Fin n → MvPolynomial (Fin n) Kf) := by
      funext i; simp
    rw [this, MvPolynomial.aeval_X_left]; rfl
  rw [hP]
  apply coeffsBounded_aeval hna hC hQ
  intro i
  rw [sub_eq_add_neg, ← map_neg]
  exact coeffsBounded_add hna (coeffsBounded_X i) (coeffsBounded_C zero_le_one (by rw [AbsoluteValue.map_neg]; exact ht0 i))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
