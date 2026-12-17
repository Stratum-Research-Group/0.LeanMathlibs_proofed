import Mathlib
import Foliation.AllRanks.Global.Stages.ValuationExtensionGaloisTransitive

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

theorem exists_valuationSubring_and_algEquiv_centred_at_two_maximal {R K N E : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field N] [Algebra K N] [IsGalois K N] [FiniteDimensional K N] [Algebra R N]
    [IsScalarTower R K N] [Field E] [Algebra K E] [Algebra N E] [IsScalarTower K N E] [Algebra R E]
    [IsScalarTower R K E] [IsScalarTower R N E] [Normal K E]
    (V : ValuationSubring K) (hVR : ∀ r : R, algebraMap R K r ∈ V)
    (hVm : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R K r ∈ V.nonunits)
    (Mt Mt' : Ideal (integralClosure R N)) [Mt.IsMaximal] [Mt'.IsMaximal] :
    ∃ W : ValuationSubring E, ∃ σ : E ≃ₐ[K] E, W.comap (algebraMap K E) = V ∧
      (∀ y : integralClosure R N, y ∈ Mt ↔ algebraMap N E y ∈ W.nonunits) ∧
      (∀ y : integralClosure R N, y ∈ Mt' ↔ σ (algebraMap N E y) ∈ W.nonunits) := by
  classical
  haveI := isInvariant_integralClosure_galois (R := R) (K := K) (N := N)
  have hu : ∀ (P : Ideal (integralClosure R N)) [P.IsMaximal], P.under R = IsLocalRing.maximalIdeal R := fun P _ =>
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal P)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R (integralClosure R N) (N ≃ₐ[K] N) Mt' Mt
    ((hu Mt').trans (hu Mt).symm)
  obtain ⟨W, hW1, hW2⟩ := exists_valuationSubring_extension_centred_at_maximal (R := R) (K := K) (N := N) (E := E) V hVR hVm Mt
  refine ⟨W, g.liftNormal E, hW1, hW2, fun y => ?_⟩
  rw [AlgEquiv.liftNormal_commutes g E (y : N)]
  have e : y ∈ Mt' ↔ g • y ∈ Mt := by
    rw [hg, Ideal.smul_mem_pointwise_smul_iff]
  rw [e, hW2]
  rfl

end Foliation.AllRanks.Global.Stages
