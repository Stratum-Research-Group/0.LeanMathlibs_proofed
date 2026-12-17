import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.FlatAdicDenseCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
universe u

namespace Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution

theorem isFlatAdicDenseCoverOfZeroLocus_adicCompletion (R : Type u) [CommRing R] [IsNoetherianRing R] (π : R) :
    IsFlatAdicDenseCoverOfZeroLocus (algebraMap R (AdicCompletion (Ideal.span {π}) R)) π := by
  have hfg : (Ideal.span {π}).FG := IsNoetherian.noetherian _
  refine ⟨?_, fun N x => ?_, fun y hy => ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff).mpr inferInstance
  · obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {π}) R N x)
    refine ⟨a, ?_⟩
    have hker : x - algebraMap R _ a ∈ (AdicCompletion.eval (Ideal.span {π}) R N).ker := by
      rw [LinearMap.mem_ker, map_sub, ← ha, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]
      simp
    rw [← AdicCompletion.pow_smul_top_eq_ker_eval hfg, Ideal.smul_top_eq_map, Ideal.span_singleton_pow,
      Ideal.map_span, Set.image_singleton, map_pow] at hker
    exact hker
  · have hle : RingHom.ker (Ideal.Quotient.mk (Ideal.span {π})) ≤ PrimeSpectrum.asIdeal y := by
      rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]; exact hy
    have := PrimeSpectrum.isPrime y
    have hp := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hle
    let ev := (AdicCompletion.evalOneₐ (Ideal.span {π})).toRingHom
    refine ⟨⟨((PrimeSpectrum.asIdeal y).map (Ideal.Quotient.mk _)).comap ev, inferInstance⟩,
      PrimeSpectrum.ext ?_⟩
    show (((PrimeSpectrum.asIdeal y).map (Ideal.Quotient.mk _)).comap ev).comap (algebraMap R _) = _
    have hc : ev.comp (algebraMap R _) = Ideal.Quotient.mk _ := RingHom.ext fun r =>
      (AdicCompletion.evalOneₐ (Ideal.span {π})).commutes r
    rw [Ideal.comap_comap, hc, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    exact sup_eq_left.2 hle

end Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution
