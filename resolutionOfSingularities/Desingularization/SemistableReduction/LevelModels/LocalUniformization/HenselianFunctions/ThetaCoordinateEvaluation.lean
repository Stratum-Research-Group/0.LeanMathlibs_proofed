import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StandardEtaleForm
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace StandardEtaleLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

theorem coe_eval_map_aeval (tt : Fin D → K) (θ : K) (P : Polynomial (MvPolynomial (Fin D) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) :
    (((P.map (MvPolynomial.aeval tt).toRingHom).eval θ : K) : Ω) =
      (P.map (MvPolynomial.aeval (fun i => (tt i : Ω))).toRingHom).eval (θ : Ω) := by
  have hc : (K.val.toRingHom).comp (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) tt).toRingHom =
      (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (fun i => (tt i : Ω))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C]; rfl
    · intro i; simp
  rw [← hc, ← Polynomial.map_map]
  conv_rhs => rw [Polynomial.eval_map, show (θ : Ω) = K.val.toRingHom θ from rfl, Polynomial.eval₂_at_apply]
  rfl

theorem eval_map_aeval_mem_adjoin (tt : Fin D → Ω) (θ : Ω) (P : Polynomial (MvPolynomial (Fin D) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) :
    (P.map (MvPolynomial.aeval tt).toRingHom).eval θ ∈
      Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert θ (Set.range tt)) := by
  rw [Polynomial.eval_eq_sum_range]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
  rw [Polynomial.coeff_map]
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

end StandardEtaleLaw
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
