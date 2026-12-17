import Mathlib
import Foliation.AllRanks.Global.Stages.ValuationExtensionComap

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

theorem exists_valuationSubring_extension_centred_at_maximal {R K N E : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field N] [Algebra K N] [IsGalois K N] [FiniteDimensional K N] [Algebra R N]
    [IsScalarTower R K N] [Field E] [Algebra K E] [Algebra N E] [IsScalarTower K N E] [Algebra R E]
    [IsScalarTower R K E] [IsScalarTower R N E] [Normal K E]
    (V : ValuationSubring K) (hVR : ∀ r : R, algebraMap R K r ∈ V)
    (hVm : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R K r ∈ V.nonunits)
    (Mt : Ideal (integralClosure R N)) [Mt.IsMaximal] :
    ∃ W : ValuationSubring E, W.comap (algebraMap K E) = V ∧
      ∀ y : integralClosure R N, y ∈ Mt ↔ algebraMap N E y ∈ W.nonunits := by
  classical
  haveI := isInvariant_integralClosure_galois (R := R) (K := K) (N := N)
  obtain ⟨W0, hW0⟩ := exists_valuationSubring_comap_eq (K := K) (E := E) V
  have hRW0 : ∀ r : R, algebraMap R E r ∈ W0 := fun r => by
    have h := hVR r
    rw [← hW0, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h; exact h
  have hRtW0 : ∀ y : integralClosure R N, algebraMap N E y ∈ W0 := fun y =>
    mem_valuationSubring_of_isIntegral W0 hRW0 (IsIntegral.algebraMap y.2)
  let ψ : integralClosure R N →+* W0 :=
    { toFun := fun y => ⟨algebraMap N E y, hRtW0 y⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp),
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ => Subtype.ext (by simp) }
  let M0 : Ideal (integralClosure R N) := (IsLocalRing.maximalIdeal W0).comap ψ
  haveI : M0.IsPrime := Ideal.comap_isPrime _ _
  have hM0 : ∀ y, y ∈ M0 ↔ algebraMap N E y ∈ W0.nonunits := fun y => by
    rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
    exact ⟨fun h => ⟨hRtW0 y, h⟩, fun ⟨_, h⟩ => h⟩

  have hint : Algebra.IsIntegral R (integralClosure R N) := inferInstance
  have key : ∀ r : R, algebraMap R (integralClosure R N) r ∈ M0 ↔ algebraMap R E r ∈ W0.nonunits := by
    intro r; rw [hM0]
    show algebraMap N E (algebraMap R N r) ∈ _ ↔ _
    rw [← IsScalarTower.algebraMap_apply]
  have hu0 : M0.under R = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (fun r hr => ?_) (fun r hr => ?_)
    · by_contra hnr
      have hunit : IsUnit r := by rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnr
      rw [Ideal.under, Ideal.mem_comap, key, ValuationSubring.mem_nonunits_iff_or] at hr
      obtain ⟨u, rfl⟩ := hunit
      have hmul : algebraMap R E (u : R) * algebraMap R E ((u⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rcases hr with h0 | hinv
      · rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
      · apply hinv; rw [inv_eq_of_mul_eq_one_right hmul]; exact hRW0 _
    · rw [Ideal.under, Ideal.mem_comap, key]
      have h := hVm r hr
      rw [← hW0, mem_nonunits_comap_ringHom, ← IsScalarTower.algebraMap_apply] at h
      exact h
  have hut : Mt.under R = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal Mt)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R (integralClosure R N) (N ≃ₐ[K] N) M0 Mt
    (hu0.trans hut.symm)
  let σ : E ≃ₐ[K] E := g.liftNormal E
  have hσ : ∀ x : N, σ (algebraMap N E x) = algebraMap N E (g x) := fun x => AlgEquiv.liftNormal_commutes g E x
  have hσi : ∀ x : N, σ.symm (algebraMap N E x) = algebraMap N E (g⁻¹ x) := fun x => by
    rw [AlgEquiv.symm_apply_eq, hσ]
    congr 1
    show x = g (g.symm x)
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨W0.comap σ.symm.toRingEquiv.toRingHom, ?_, fun y => ?_⟩
  · ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hW0, ValuationSubring.mem_comap]
    show σ.symm (algebraMap K E x) ∈ W0 ↔ _
    rw [AlgEquiv.commutes]
  · rw [mem_nonunits_comap_ringEquiv W0 σ.symm.toRingEquiv]
    show y ∈ Mt ↔ σ.symm (algebraMap N E y) ∈ W0.nonunits
    rw [hσi, hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hM0]
    rfl

end Foliation.AllRanks.Global.Stages
