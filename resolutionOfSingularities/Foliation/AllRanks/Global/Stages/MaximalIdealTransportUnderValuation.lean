import Mathlib
import Foliation.AllRanks.Global.Stages.TwoMaximalIdealsOneValuation

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

theorem exists_algEquiv_centre_eq_maximal {R K N E : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field N] [Algebra K N] [IsGalois K N] [FiniteDimensional K N] [Algebra R N]
    [IsScalarTower R K N] [Field E] [Algebra K E] [Algebra N E] [IsScalarTower K N E] [Algebra R E]
    [IsScalarTower R K E] [IsScalarTower R N E] [Normal K E]
    (W : ValuationSubring E) (hRW : ∀ r : R, algebraMap R E r ∈ W)
    (hRm : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R E r ∈ W.nonunits)
    (Mt : Ideal (integralClosure R N)) [Mt.IsMaximal] :
    ∃ σ : E ≃ₐ[K] E, ∀ y : integralClosure R N, y ∈ Mt ↔ σ (algebraMap N E y) ∈ W.nonunits := by
  classical
  haveI := isInvariant_integralClosure_galois (R := R) (K := K) (N := N)
  have hRtW : ∀ y : integralClosure R N, algebraMap N E y ∈ W := fun y =>
    mem_valuationSubring_of_isIntegral W hRW (IsIntegral.algebraMap y.2)
  let ψ : integralClosure R N →+* W :=
    { toFun := fun y => ⟨algebraMap N E y, hRtW y⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp),
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ => Subtype.ext (by simp) }
  let MW : Ideal (integralClosure R N) := (IsLocalRing.maximalIdeal W).comap ψ
  haveI : MW.IsPrime := Ideal.comap_isPrime _ _
  have hMW : ∀ y, y ∈ MW ↔ algebraMap N E y ∈ W.nonunits := fun y => by
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    exact ⟨fun h => ⟨hRtW y, h⟩, fun ⟨_, h⟩ => h⟩
  have key : ∀ r : R, algebraMap R (integralClosure R N) r ∈ MW ↔ algebraMap R E r ∈ W.nonunits := by
    intro r; rw [hMW]
    show algebraMap N E (algebraMap R N r) ∈ _ ↔ _
    rw [← IsScalarTower.algebraMap_apply]
  have huW : MW.under R = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (fun r hr => ?_) (fun r hr => ?_)
    · by_contra hnr
      have hunit : IsUnit r := by rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnr
      rw [Ideal.under, Ideal.mem_comap, key, ValuationSubring.mem_nonunits_iff_or] at hr
      obtain ⟨u, rfl⟩ := hunit
      have hmul : algebraMap R E (u : R) * algebraMap R E ((u⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rcases hr with h0 | hinv
      · rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
      · apply hinv; rw [inv_eq_of_mul_eq_one_right hmul]; exact hRW _
    · rw [Ideal.under, Ideal.mem_comap, key]; exact hRm r hr
  have hut : Mt.under R = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal Mt)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R (integralClosure R N) (N ≃ₐ[K] N) Mt MW
    (hut.trans huW.symm)
  refine ⟨g.liftNormal E, fun y => ?_⟩
  rw [AlgEquiv.liftNormal_commutes g E (y : N)]
  have e : y ∈ Mt ↔ g • y ∈ MW := by rw [hg, Ideal.smul_mem_pointwise_smul_iff]
  rw [e, hMW]
  rfl

end Foliation.AllRanks.Global.Stages
