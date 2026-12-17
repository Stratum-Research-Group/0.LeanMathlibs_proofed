import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem quotient_mk_eq_algebraMap_eval {s : ℕ} (π : g.vE.integer) (p : MvPolynomial (Fin (0 + 1)) g.vE.integer) :
    (Ideal.Quotient.mk _ p : Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing g.vE.integer 0 π) =
      algebraMap g.vE.integer (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing g.vE.integer 0 π) (MvPolynomial.eval (fun _ => π) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; rfl
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, hp, map_mul, map_mul, MvPolynomial.eval_X]
    congr 1
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    have : (Ideal.Quotient.mk _ (MvPolynomial.X 0) : Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing g.vE.integer 0 π) =
        Ideal.Quotient.mk _ (MvPolynomial.C π) := by
      rw [Ideal.Quotient.eq]
      apply Ideal.subset_span
      simp
    rw [this]; rfl

theorem exists_mvPolynomial_aeval_eq {s : ℕ} (π : g.vE.integer) (E : Subalgebra g.vE.integer K)
    (f : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing g.vE.integer 0 0 s π →ₐ[g.vE.integer] E) (W : Fin s → K)
    (hW : ∀ l, ((f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.residueVar g.vE.integer 0 0 s π l) : E) : K) = W l) (b : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing g.vE.integer 0 0 s π) :
    ∃ P : MvPolynomial (Fin s) g.vE.integer, ((f b : E) : K) = MvPolynomial.aeval W P := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨MvPolynomial.C (MvPolynomial.eval (fun _ => π) p), ?_⟩
    rw [quotient_mk_eq_algebraMap_eval (s := s) π p, MvPolynomial.aeval_C]
    have : MvPolynomial.C (algebraMap g.vE.integer (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing g.vE.integer 0 π) (MvPolynomial.eval (fun _ => π) p)) =
        algebraMap g.vE.integer (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing g.vE.integer 0 0 s π) (MvPolynomial.eval (fun _ => π) p) := rfl
    rw [this, AlgHom.commutes]; rfl
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp; obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [map_add, Subalgebra.coe_add, hP, hQ, map_add]⟩
  | mul_X p n hp =>
    obtain ⟨P, hP⟩ := hp
    rcases n with j | l
    · exact j.elim0
    · refine ⟨P * MvPolynomial.X l, ?_⟩
      rw [map_mul, Subalgebra.coe_mul, hP, map_mul, MvPolynomial.aeval_X, ← hW l]; rfl

end Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation
