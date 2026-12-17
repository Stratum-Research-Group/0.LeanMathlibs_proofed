import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialSpanExponents
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BallNormStability
namespace FamilyConjugation
namespace AdditiveSystemSolutions
variable {F : Type u} [Field F] {e q : ℕ}

theorem exists_eval_xPowAdd_eq [IsAlgClosed F] (g : Fin e → MvPolynomial (Fin e) F) (hg : ∀ l, (g l).totalDegree < q)
    (y : Fin e → F) : ∃ x : Fin e → F, ∀ l, eval x (xPowAdd q g l) = y l := by
  classical
  haveI := module_finite_adjoin_xPowAdd g hg
  haveI : Algebra.IsIntegral (Algebra.adjoin F (Set.range (xPowAdd q g))) (MvPolynomial (Fin e) F) := inferInstance
  haveI : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range (xPowAdd q g))) (MvPolynomial (Fin e) F) := inferInstance
  have hB : IsTranscendenceBasis F (xPowAdd q g) :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F (xPowAdd q g) (by simp)
  have hind : AlgebraicIndependent F (xPowAdd q g) := hB.1
  let ev : Algebra.adjoin F (Set.range (xPowAdd q g)) →ₐ[F] F := (aeval y).comp hind.aevalEquiv.symm.toAlgHom
  have hsurj : Function.Surjective ev := fun c => ⟨algebraMap F _ c, by simp [ev]⟩
  haveI hm : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hsurj
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial (Fin e) F)
    (RingHom.ker ev) (by
      intro r hr
      rw [RingHom.mem_ker] at hr
      have : r = 0 := Subtype.ext hr
      rw [this]; exact zero_mem _)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal F hQ
  refine ⟨x, fun l => ?_⟩
  have hX : hind.aevalEquiv.symm ⟨xPowAdd q g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ = X l := by
    rw [AlgEquiv.symm_apply_eq]; apply Subtype.ext; simp
  have hmem : (⟨xPowAdd q g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : Algebra.adjoin F (Set.range (xPowAdd q g))) -
      algebraMap F _ (y l) ∈ RingHom.ker ev := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
    show aeval y (hind.aevalEquiv.symm _) - y l = 0
    rw [hX, aeval_X, sub_self]
  rw [← hQc, Ideal.mem_comap] at hmem
  have e1 : algebraMap (Algebra.adjoin F (Set.range (xPowAdd q g))) (MvPolynomial (Fin e) F)
      ((⟨xPowAdd q g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : Algebra.adjoin F (Set.range (xPowAdd q g))) -
        algebraMap F _ (y l)) = xPowAdd q g l - C (y l) := by
    rw [map_sub]; rfl
  rw [e1, hx, mem_vanishingIdeal_singleton_iff, map_sub, aeval_C, sub_eq_zero] at hmem
  exact hmem

end AdditiveSystemSolutions
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
