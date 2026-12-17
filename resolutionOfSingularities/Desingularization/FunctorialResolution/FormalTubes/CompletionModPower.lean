import Desingularization.FunctorialResolution.FormalTubes.RegularityConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open AdicCompletion

lemma adicCompletion_mem_span_pow_iff_eval_eq_zero (S : Type u) [CommRing S] [IsNoetherianRing S] (t : S) (n : ℕ) (x : ParameterCompletion S t) :
    x ∈ Ideal.span {algebraMap S (ParameterCompletion S t) t ^ n} ↔ eval (Ideal.span {t}) S n x = 0 := by
  have hfg : (Ideal.span {t} : Ideal S).FG := ⟨{t}, by simp⟩
  have hker := AdicCompletion.pow_smul_top_eq_ker_eval (M := S) (n := n) hfg
  change x ∈ Ideal.span {algebraMap S (AdicCompletion (Ideal.span {t}) S) t ^ n} ↔ _
  rw [← LinearMap.mem_ker, ← hker, Ideal.span_singleton_pow, Ideal.smul_top_eq_map,
    Submodule.restrictScalars_mem, Ideal.map_span, Set.image_singleton, map_pow]

theorem adicCompletion_mod_pow_bijective : ParameterCompletionModPow.{u} := by
  intro S _ _ t n
  refine ⟨fun x => ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ (eval (Ideal.span {t}) S n x)
    refine ⟨s, ?_⟩
    rw [adicCompletion_mem_span_pow_iff_eval_eq_zero, map_sub, ← hs]
    change _ - eval (Ideal.span {t}) S n (algebraMap S (AdicCompletion (Ideal.span {t}) S) s) = 0
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, sub_self]
  · rw [adicCompletion_mem_span_pow_iff_eval_eq_zero] at hs
    change eval (Ideal.span {t}) S n (algebraMap S (AdicCompletion (Ideal.span {t}) S) s) = 0 at hs
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top] at hs
    exact hs

end Desingularization.FunctorialResolution.FormalTubes
