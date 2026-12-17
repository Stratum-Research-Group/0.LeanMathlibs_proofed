import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.RegularLocalRingQuotientByNonSquare
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.RegularSequenceOfLength
noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IsWeaklyRegularOfHeightOfListEqLength

universe u

open IsLocalRing RingTheory.Sequence Pointwise

theorem hasRegularSequenceOfLength_self_of_spanFinrank_eq : ∀ (e : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    (maximalIdeal R).spanFinrank = e → HasRegularSequenceOfLength (R := R) R e
  | 0, R, _, _, _ => ⟨[], rfl, by simp, IsRegular.nil R R⟩
  | e + 1, R, _, _, he => by
    have hdom : IsDomain R := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing R).1
    have hsq : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := by
      intro hle
      have hbot : maximalIdeal R = ⊥ := by
        refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
          (IsNoetherian.noetherian _) ?_ ?_
        · rw [smul_eq_mul, ← pow_two]; exact hle
        · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      rw [hbot, Submodule.spanFinrank_bot] at he
      omega
    obtain ⟨f, hfm, hf2⟩ := Set.not_subset.mp hsq
    have hf0 : f ≠ 0 := by rintro rfl; exact hf2 (zero_mem _)
    have hreg : IsSMulRegular R f := fun a b h => mul_left_cancel₀ hf0 h
    have : IsRegularLocalRing (R ⧸ Ideal.span {f}) :=
      Desingularization.LogResolution.ExistenceOfResolution.RegularLocalQuotient.isRegularLocalRing_quotient_of_not_mem_sq hfm hf2
    have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg hfm
    have h1 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
      IsRegularLocalRing.spanFinrank_maximalIdeal
    have h2 : ((maximalIdeal (R ⧸ Ideal.span {f})).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (R ⧸ Ideal.span {f}) := IsRegularLocalRing.spanFinrank_maximalIdeal
    have he' : (maximalIdeal (R ⧸ Ideal.span {f})).spanFinrank = e := by
      rw [he] at h1
      rw [← h1, ← h2] at hdim
      have h3 : (((maximalIdeal (R ⧸ Ideal.span {f})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) =
          ((e + 1 : ℕ) : WithBot ℕ∞) := by push_cast; exact hdim
      have h4 := WithBot.coe_inj.mp h3
      have h5 := ENat.natCast_inj.mp h4
      omega
    obtain ⟨rs', hl, hm', hr'⟩ := hasRegularSequenceOfLength_self_of_spanFinrank_eq e (R ⧸ Ideal.span {f}) he'
    let g := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {f}))
    let rs := rs'.map g
    have hmap : rs.map (algebraMap R (R ⧸ Ideal.span {f})) = rs' := by
      simp only [rs, List.map_map, Ideal.Quotient.algebraMap_eq]
      conv_rhs => rw [← List.map_id rs']
      refine List.map_congr_left fun a _ => ?_
      exact Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span {f})) a
    have hmem : ∀ r ∈ f :: rs, r ∈ maximalIdeal R := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hfm
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        by_contra hna
        have hu : IsUnit (g a) := (IsLocalRing.notMem_maximalIdeal).mp hna
        have hu' : IsUnit a := by
          have := hu.map (Ideal.Quotient.mk (Ideal.span {f}))
          rwa [Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span {f})) a] at this
        exact (IsLocalRing.notMem_maximalIdeal.mpr hu') (hm' a ha)
    have hw1 : IsWeaklyRegular (R ⧸ Ideal.span {f}) rs := by
      have := hr'.toIsWeaklyRegular
      rw [← hmap] at this
      exact (isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.span {f}) (R ⧸ Ideal.span {f}) rs).mp this
    have hsm : f • (⊤ : Submodule R R) = Ideal.span {f} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    have hw2 : IsWeaklyRegular (QuotSMulTop f R) rs :=
      (LinearEquiv.isWeaklyRegular_congr (Submodule.quotEquivOfEq _ _ hsm) rs).mpr hw1
    have hw : IsWeaklyRegular R (f :: rs) := (isWeaklyRegular_cons_iff R f rs).mpr ⟨hreg, hw2⟩
    refine ⟨f :: rs, by simp [rs, hl], hmem, ?_⟩
    exact IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R hmem hw

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IsWeaklyRegularOfHeightOfListEqLength

end
