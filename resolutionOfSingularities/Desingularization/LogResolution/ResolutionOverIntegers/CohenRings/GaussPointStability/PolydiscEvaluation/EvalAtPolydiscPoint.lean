import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.RangeOfExtensionField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation (laurentSubalgebra evalToLaurentSubalgebra evalToField_C evalToField_X exists_laurentSubalgebra_lift)
universe u

theorem existsEvalAtPolydiscPoint (k : Type u) [CommRing k] [IsLocalRing k] : ExistsEvalAtPolydiscPoint k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ _ _ _ F₀ N l X' _ P _ S q hq ξ hξ hΦ
  haveI := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V ξ hξ).2.1
  obtain ⟨φS, hφS⟩ : ∃ φS : S.c.S →+* UntiltField V ξ,
      ∀ s, φS s = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (q.2.1 (S.J s))) :=
    ⟨(algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp ((Ideal.Quotient.mk _).comp (q.2.1.toRingHom.comp S.J)),
      fun _ => rfl⟩
  have hker : ∀ s ∈ Ideal.span {S.c.C.definingEquation p}, φS s = 0 := by
    intro s hs
    rw [Ideal.mem_span_singleton] at hs
    obtain ⟨t, rfl⟩ := hs
    have hΦ' : q.2.1 (distinguishedPowerSeries (∏ i, S.τ i ^ S.c.C.α i) S.h) ∈ Ideal.span {ξ} := hΦ
    rw [map_mul, hφS, S.phi, Ideal.Quotient.eq_zero_iff_mem.mpr hΦ', map_zero, zero_mul]
  let φF : S.c.S ⧸ Ideal.span {S.c.C.definingEquation p} →+* UntiltField V ξ := Ideal.Quotient.lift _ φS hker
  let φA : S.c.A →+* UntiltField V ξ := φF.comp S.c.fch.ι
  have hφA : ∀ (a : S.c.A) (s : S.c.S), Ideal.Quotient.mk _ s = S.c.fch.ι a → φA a = φS s := by
    intro a s hs
    show φF (S.c.fch.ι a) = φS s
    rw [← hs]; exact Ideal.Quotient.lift_mk _ _ _
  have hπ0 : φA (boundaryMonomial S.c) ≠ 0 := by
    rw [hφA _ S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm, hφS]
    exact algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V hξ (untiltNorm_eval_monomial_ne_zero V S.c.C S.j S.τ S.J S.lift.2.1 S.isFormalExpansionMap q.1 q.2.1 hq hξ)
  have hπK : ((boundaryMonomial S.c : S.c.A) : K) ≠ 0 := by
    intro h
    have : boundaryMonomial S.c = 0 := Subtype.ext h
    exact hπ0 (by rw [this, map_zero])
  obtain ⟨w, hw⟩ : ∃ w : Fin l → UntiltField V ξ, ∀ i, w i =
      algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (S.vb i * q.2.2 i))) :=
    ⟨_, fun _ => rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i
    rw [hw]
    apply algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V hξ
    apply untiltNorm_teichmuller_mul_unit_ne_zero V hξ _ (q.2.2 i)
    intro hb
    obtain ⟨hR, hη⟩ := S.tilt i
    apply S.vne i
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
    rw [dif_pos hR, hη, hb, WittVector.teichmuller_zero, map_zero, map_zero]
    exact_mod_cast ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V P.ξ P.dist).2.2.2.2.1 0).mpr rfl
  obtain ⟨e, heC, heX⟩ := exists_laurentSubalgebra_lift S.c.A (boundaryMonomial S.c) X'.v hπK X'.indep φA w hπ0 hw0
  refine ⟨e.comp (Subalgebra.inclusion (laurentSubalgebra_eq S.c X'.v).le).toRingHom, ?_, ?_⟩
  · intro a s hs hL
    rw [RingHom.comp_apply]
    have : (Subalgebra.inclusion (laurentSubalgebra_eq S.c X'.v).le).toRingHom ⟨toExtensionField S.c a, hL⟩ =
        evalToLaurentSubalgebra S.c.A (boundaryMonomial S.c) X'.v (MvPolynomial.C a) :=
      Subtype.ext (evalToField_C _ _ _).symm
    rw [this, heC, hφA a s hs, hφS]
  · intro i hi
    rw [RingHom.comp_apply]
    have : (Subalgebra.inclusion (laurentSubalgebra_eq S.c X'.v).le).toRingHom ⟨X'.v i, hi⟩ =
        evalToLaurentSubalgebra S.c.A (boundaryMonomial S.c) X'.v (MvPolynomial.X i) :=
      Subtype.ext (evalToField_X _ _ _).symm
    rw [this, heX, hw]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
