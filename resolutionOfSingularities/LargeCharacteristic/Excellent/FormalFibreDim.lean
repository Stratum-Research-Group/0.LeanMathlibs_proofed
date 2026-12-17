import LargeCharacteristic.Excellent.Unmixed
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Foundations.FormalFibre
import LargeCharacteristic.Foundations.CompletionQuotient

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsDomain O]

theorem excFormalFibreDim_eq (hO : IsExcellentRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes) :
    ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = ringKrullDim (O ⧸ P) := by
  classical
  haveI : IsNoetherianRing O := hO.1
  haveI : IsLocalRing (O ⧸ P) := IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have hO' : IsExcellentRing (O ⧸ P) := ⟨inferInstance, gRingStable_quotient P hO.2.1,
    finiteTypeStable_jTwo hO.2.2.1, finiteTypeStable_universallyCatenary hO.2.2.2⟩
  have hK : (maximalIdeal O).map (Ideal.Quotient.mk P) = maximalIdeal (O ⧸ P) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨e0, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ P)) hK
  let e := (Ideal.quotEquivOfEq (by rw [Ideal.mk_ker] :
    P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) =
      (RingHom.ker (Ideal.Quotient.mk P)).map (algebraMap O (AdicCompletion (maximalIdeal O) O)))).trans e0
  let π : AdicCompletion (maximalIdeal O) O →+* AdicCompletion (maximalIdeal (O ⧸ P)) (O ⧸ P) :=
    e.toRingHom.comp (Ideal.Quotient.mk _)
  have hπs : Function.Surjective π := e.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
    ext d
    simp only [π, RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hyP : P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ y := hy.1.2
  haveI hyp : y.IsPrime := hy.1.1
  let y' := y.map π
  have hcomap : y'.comap π = y := by
    rw [Ideal.comap_map_of_surjective _ hπs, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr hyP]
  haveI hy'p : y'.IsPrime := Ideal.map_isPrime_of_surjective hπs (by rw [hker]; exact hyP)
  have hy'min : y' ∈ minimalPrimes (AdicCompletion (maximalIdeal (O ⧸ P)) (O ⧸ P)) := by
    refine ⟨⟨hy'p, bot_le⟩, fun Q' hQ' hQ'le => ?_⟩
    haveI := hQ'.1
    have h1 : Q'.comap π ∈ {J | J.IsPrime ∧ P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ J} :=
      ⟨Ideal.comap_isPrime _ _, by
        rw [← hker]
        intro d hd
        rw [Ideal.mem_comap, RingHom.mem_ker.mp hd]
        exact Q'.zero_mem⟩
    have h2 : Q'.comap π ≤ y := by rw [← hcomap]; exact Ideal.comap_mono hQ'le
    have h3 := hy.2 h1 h2
    rw [← Ideal.map_comap_of_surjective π hπs Q']
    exact Ideal.map_mono h3
  have hdim := unmixed_dim hO' y' hy'min
  have hq : RingHom.ker ((Ideal.Quotient.mk y').comp π) = y := by
    ext d
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hcomap]
  have hsurj2 : Function.Surjective ((Ideal.Quotient.mk y').comp π) :=
    Ideal.Quotient.mk_surjective.comp hπs
  let E : (AdicCompletion (maximalIdeal O) O ⧸ y) ≃+*
      (AdicCompletion (maximalIdeal (O ⧸ P)) (O ⧸ P) ⧸ y') :=
    (Ideal.quotEquivOfEq hq.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj2)
  rw [ringKrullDim_eq_of_ringEquiv E, hdim]

end Excellent

end LargeCharacteristic

end
