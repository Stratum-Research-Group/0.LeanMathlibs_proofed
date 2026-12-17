import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InverseSubstitution
open MvPowerSeries Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree

theorem algebraicIndependent_of_det_linearCoeff_submatrix_ne_zero {L : Type*} [Field L] {σ σ' : Type*} [Fintype σ] [DecidableEq σ] [Finite σ']
    (F : σ → MvPowerSeries σ' L) (a : σ → σ')
    (hdet : Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i)) ≠ 0) :
    AlgebraicIndependent L F := by
  classical
  let c : σ → L := fun i => constantCoeff (F i)
  let F' : σ → MvPowerSeries σ' L := fun i => F i - C (c i)
  have hF'0 : ∀ i, constantCoeff (F' i) = 0 := fun i => by simp [F', c]
  have hlin : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F' i)) =
      Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (F i) := by
    ext i l; simp [F', coeff_C]
  obtain ⟨c', -, -, hc'⟩ := exists_subst_leftInverse_of_det_inv_mem (⊤ : Subring L) F' a (fun i d => Subring.mem_top _) hF'0
    (by rw [hlin]; exact ⟨Subring.mem_top _, hdet, Subring.mem_top _⟩)
  have hinj' : Function.Injective
      (MvPolynomial.aeval F' : MvPolynomial σ L →ₐ[L] MvPowerSeries σ' L) := by
    intro p q hpq
    have h1 : ∀ p : MvPolynomial σ L,
        subst c' (MvPolynomial.aeval F' p) = (p : MvPowerSeries σ L) :=
      fun p => by rw [← subst_coe, hc']
    have := congrArg (subst c') hpq
    rw [h1, h1] at this
    exact MvPolynomial.coe_injective _ _ this
  let T : MvPolynomial σ L →ₐ[L] MvPolynomial σ L :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (c i)
  let T' : MvPolynomial σ L →ₐ[L] MvPolynomial σ L :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (c i)
  have hTT : T'.comp T = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [T, T']
  have hcomp : (MvPolynomial.aeval F').comp T = MvPolynomial.aeval F := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [T, F', c, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C]
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, sub_add_cancel]
  unfold AlgebraicIndependent
  intro p q hpq
  have h2 : MvPolynomial.aeval F' (T p) = MvPolynomial.aeval F' (T q) := by
    rw [← AlgHom.comp_apply, hcomp, hpq, ← hcomp, AlgHom.comp_apply]
  have h3 := congrArg T' (hinj' h2)
  rwa [← AlgHom.comp_apply, hTT, ← AlgHom.comp_apply, hTT, AlgHom.id_apply,
    AlgHom.id_apply] at h3
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree
