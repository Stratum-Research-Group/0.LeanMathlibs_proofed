import Desingularization.SemistableReduction.StableCharts.ChartCoordinates
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace CompositionLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LawPowerSeries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

theorem coe_evalPrimitiveCoordinates (tt : Fin D → K) (θ : K) (p : MvPolynomial (Option (Fin D)) k) :
    ((evalPrimitiveCoordinates k tt θ p : K) : Ω) = MvPolynomial.aeval (fun o : Option (Fin D) => o.elim (θ : Ω) (fun i => (tt i : Ω))) p := by
  have h := MvPolynomial.comp_aeval (R := k) (f := fun o : Option (Fin D) => o.elim θ tt) K.val
  have h2 : (fun o : Option (Fin D) => K.val (o.elim θ tt)) = fun o => o.elim (θ : Ω) (fun i => (tt i : Ω)) := by
    funext o
    cases o <;> rfl
  rw [h2] at h
  exact AlgHom.congr_fun h p

theorem coe_eval_map_aeval (tt : Fin D → K) (θ : K) (P : Polynomial (MvPolynomial (Fin D) k)) :
    (((P.map (MvPolynomial.aeval tt).toRingHom).eval θ : K) : Ω) =
      (P.map (MvPolynomial.aeval (fun i => (tt i : Ω))).toRingHom).eval (θ : Ω) := by
  have hc : (K.val.toRingHom).comp (MvPolynomial.aeval (R := k) tt).toRingHom =
      (MvPolynomial.aeval (R := k) (fun i => (tt i : Ω))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  rw [← hc, ← Polynomial.map_map]
  conv_rhs => rw [Polynomial.eval_map, show (θ : Ω) = K.val.toRingHom θ from rfl, Polynomial.eval₂_at_apply]
  rfl

theorem eval_map_aeval_mem_adjoin (tt : Fin D → Ω) (θ : Ω) (P : Polynomial (MvPolynomial (Fin D) k)) :
    (P.map (MvPolynomial.aeval tt).toRingHom).eval θ ∈ Algebra.adjoin k (insert θ (Set.range tt)) := by
  rw [Polynomial.eval_eq_sum_range]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
  rw [Polynomial.coeff_map]
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

end CompositionLaw
end Desingularization.SemistableReduction.FormalFlows
