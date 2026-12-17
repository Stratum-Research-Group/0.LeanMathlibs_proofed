import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatOfFlatQuotient
open IsLocalRing TensorProduct RingTheory.Sequence
open scoped Pointwise

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace MiracleFlatness

theorem maximalIdeal_quotient {A : Type*} [CommRing A] [IsLocalRing A] (K : Ideal A) (hK : K ≤ maximalIdeal A) :
    letI := isLocalRing_quotient_of_le_maximalIdeal K hK; maximalIdeal (A ⧸ K) = (maximalIdeal A).map (Ideal.Quotient.mk K) := by
  letI := isLocalRing_quotient_of_le_maximalIdeal K hK
  ext y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  constructor
  · intro h
    have ha : a ∈ maximalIdeal A := by
      by_contra ha
      rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at ha
      exact (mem_maximalIdeal _).1 h (ha.map _)
    exact Ideal.mem_map_of_mem _ ha
  · intro h
    exact Ideal.map_le_iff_le_comap.2 (fun b hb => Ideal.mem_comap.2 (mk_mem_maximalIdeal_quotient K hK hb)) h

theorem flat_of_maximalIdeal_eq_ofList_of_isWeaklyRegular (hLC : LocalFlatnessCriterion.{u,v,v}) : ∀ (n : ℕ) (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (B : Type v) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (xs : List A), xs.length = n → maximalIdeal A = Ideal.ofList xs → IsWeaklyRegular A xs →
      IsWeaklyRegular B xs → Module.Flat A B := by
  intro n
  induction n with
  | zero =>
    intro A _ _ _ B _ _ _ _ _ xs hl hmax _ _
    obtain rfl := List.length_eq_zero_iff.1 hl
    rw [Ideal.ofList_nil] at hmax
    letI := (IsLocalRing.isField_iff_maximalIdeal_eq.2 hmax).toField
    exact Module.Flat.of_free
  | succ n ih =>
    intro A _ _ _ B _ _ _ _ _ xs hl hmax hA hB
    cases xs with
    | nil => simp at hl
    | cons x rest =>
    obtain ⟨hxA, hrA⟩ := (isWeaklyRegular_cons_iff A x rest).1 hA
    obtain ⟨hxB, hrB⟩ := (isWeaklyRegular_cons_iff B x rest).1 hB
    have hxm : x ∈ maximalIdeal A := by rw [hmax]; exact Ideal.subset_span (by simp)
    set I := Ideal.span {x} with hIdef
    have hI : I ≤ maximalIdeal A := (Ideal.span_singleton_le_iff_mem _).2 hxm
    set K := I.map (algebraMap A B) with hKdef
    have hK : K ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.2 (fun a ha => map_nonunit _ a (hI ha))
    letI := isLocalRing_quotient_of_le_maximalIdeal I hI
    letI := isLocalRing_quotient_of_le_maximalIdeal K hK
    haveI : IsLocalHom (algebraMap (A ⧸ I) (B ⧸ K)) := by
      refine ⟨fun c hc => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [Ideal.Quotient.algebraMap_quotient_map_quotient] at hc
      by_contra hna
      have ha : a ∈ maximalIdeal A := by
        by_contra ha
        rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at ha
        exact hna (ha.map _)
      exact not_isUnit_mk_of_mem_maximalIdeal K hK (map_nonunit _ a ha) hc
    let mkA := Ideal.Quotient.mk I
    let eA : QuotSMulTop x A ≃ₗ[A] A ⧸ I :=
      equivOfSurjectiveOfKerEq (x • (⊤ : Submodule A A)).mkQ (Ideal.Quotient.mkₐ A I).toLinearMap (Submodule.mkQ_surjective _)
        (Ideal.Quotient.mkₐ_surjective A _) (by
          ext y
          rw [Submodule.ker_mkQ, LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_smul_pointwise_iff_exists, hIdef, Ideal.mem_span_singleton']
          constructor
          · rintro ⟨b, -, rfl⟩; exact ⟨b, by simp [mul_comm]⟩
          · rintro ⟨a, rfl⟩; exact ⟨a, trivial, by simp [mul_comm]⟩)
    let eB : QuotSMulTop x B ≃ₗ[A] B ⧸ K :=
      equivOfSurjectiveOfKerEq (x • (⊤ : Submodule A B)).mkQ (Ideal.Quotient.mkₐ A K).toLinearMap (Submodule.mkQ_surjective _)
        (Ideal.Quotient.mkₐ_surjective A _) (by
          ext y
          rw [Submodule.ker_mkQ, LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_smul_pointwise_iff_exists, hKdef, hIdef, Ideal.map_span,
            Set.image_singleton, Ideal.mem_span_singleton']
          constructor
          · rintro ⟨b, -, rfl⟩; exact ⟨b, by simp [Algebra.smul_def, mul_comm]⟩
          · rintro ⟨a, rfl⟩; exact ⟨a, trivial, by simp [Algebra.smul_def, mul_comm]⟩)
    have hrA' : IsWeaklyRegular (A ⧸ I) (rest.map mkA) := by
      have h1 := (eA.isWeaklyRegular_congr rest).1 hrA
      have h2 := (isWeaklyRegular_map_algebraMap_iff (A ⧸ I) (A ⧸ I) rest).2 h1
      rwa [Ideal.Quotient.algebraMap_eq] at h2
    have hrB' : IsWeaklyRegular (B ⧸ K) (rest.map mkA) := by
      have h1 := (eB.isWeaklyRegular_congr rest).1 hrB
      have h2 := (isWeaklyRegular_map_algebraMap_iff (A ⧸ I) (B ⧸ K) rest).2 h1
      rwa [Ideal.Quotient.algebraMap_eq] at h2
    have hmax' : maximalIdeal (A ⧸ I) = Ideal.ofList (rest.map mkA) := by
      rw [maximalIdeal_quotient I hI, hmax, Ideal.map_ofList, List.map_cons, Ideal.ofList_cons]
      have : mkA x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x)
      rw [this, Ideal.span_singleton_eq_bot.2 rfl, bot_sup_eq]
    haveI := ih (A ⧸ I) (B ⧸ K) (rest.map mkA) (by simp at hl ⊢; omega) hmax' hrA' hrB'
    exact flat_of_flat_quotient_span_singleton hLC x hxA hxB (map_nonunit _ x hxm) this

end MiracleFlatness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
