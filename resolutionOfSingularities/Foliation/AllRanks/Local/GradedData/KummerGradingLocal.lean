import Foliation.AllRanks.Local.GradedData.KummerNormalisationBasics

universe u

namespace Foliation.AllRanks.Local.GradedData

set_option linter.style.haveILetI false

open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels Curves.GlobalStep Curves.LocalToGlobal

section aux

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

theorem isNonunitIn_iff_not_isUnit (S : Subalgebra k L) (x : S) : IsNonunitIn (S : Set L) (x : L) ↔ ¬ IsUnit x := by
  constructor
  · rintro (h0 | hinv) hu
    · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hu
      have e : (x : L) * v = 1 := congrArg Subtype.val hv
      rw [h0, zero_mul] at e
      exact zero_ne_one e
    · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hu
      have e : (x : L) * v = 1 := congrArg Subtype.val hv
      apply hinv
      rw [← eq_inv_of_mul_eq_one_right e]
      exact v.2
  · intro h
    by_contra hc
    simp only [IsNonunitIn, not_or, not_not] at hc
    obtain ⟨h0, hinv⟩ := hc
    exact h (IsUnit.of_mul_eq_one (⟨_, hinv⟩ : S) (Subtype.ext (mul_inv_cancel₀ h0)))

end aux

section main

variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L]

theorem base_mem_normalisationInKummerField_iff {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    {Ot : Subalgebra k L} (hS : KummerRootData y m G n ζ Ot) (c : K) :
    algebraMap K L c ∈ normalisationInKummerField y n ↔ c ∈ y := by
  constructor
  · intro h
    exact mem_of_isIntegralOverSubalgebra_of_kummerRootData hS ((mem_normalizationInExtension_iff y _).1 (mem_otv_of_isIntegral (mem_kummerIntegralClosure.mp h).2))
  · intro hc
    exact mem_kummerIntegralClosure.mpr ⟨IntermediateField.algebraMap_mem _ c,
      isIntegral_of_mem_otv ((mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algebraMap y hc))⟩

theorem laurentMonomial_neg {r : ℕ} {n : Fin r → L} (hn0 : ∀ i, n i ≠ 0) (a : Fin r → ℤ) :
    laurentMonomial n (-a) = (kummerMonomial n a)⁻¹ := by
  have h := kummerMonomial_add hn0 (-a) a
  rw [neg_add_cancel, kummerMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem kummerMonomial_mem_adjoin_roots {r : ℕ} (n : Fin r → L) (a : Fin r → ℤ) :
    kummerMonomial n a ∈ IntermediateField.adjoin K (Set.range n) :=
  prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K _ (Set.mem_range_self i)) _

theorem mul_laurentMonomial_mem_normalisationInKummerField_iff {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    {M : Ideal (normalizationInExtension (L := L) y)} (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) (hW : PartOfRegularParametersAt n (normalizationInExtension (L := L) y) M)
    (c : K) (a : Fin r → ℤ) :
    algebraMap K L c * kummerMonomial n a ∈ normalisationInKummerField y n ↔ algebraMap K L c * kummerMonomial n a ∈ Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M := by
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  have hS' := hS
  obtain ⟨-, -, -, -, hm, -, hn, -, -, -⟩ := hS'
  constructor
  · intro h
    exact Curves.LocalToGlobal.le_localizationAt _ M (normalisationInKummerField_le_otv y n h)
  · intro h
    refine mem_kummerIntegralClosure.mpr ⟨mul_mem (IntermediateField.algebraMap_mem _ c) (kummerMonomial_mem_adjoin_roots n a), isIntegral_of_mem_otv ?_⟩
    refine mem_of_forall_mem_localizationAt_maximal fun M' hM' => ?_
    obtain ⟨σ, hσ⟩ := galois_transitive_on_localizationAt hS M M' hW.1 hM'
    rw [hσ]
    have e : σ.symm (algebraMap K L c * kummerMonomial n a) = Curves.LocalToGlobal.kummerCharacter n σ.symm a * (algebraMap K L c * kummerMonomial n a) := by
      rw [map_mul, AlgEquiv.commutes, map_kummerMonomial hn0]; ring
    have hchi : Curves.LocalToGlobal.kummerCharacter n σ.symm a ^ m = 1 := by
      rw [Curves.LocalToGlobal.kummerCharacter, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        kummerRootRatio_pow_eq_one m hn0 (fun i => ⟨G i, hn i⟩), one_zpow]
    rw [e]
    exact (Desingularization.LogRegularModels.localizationAt _ M).mul_mem (Curves.LocalToGlobal.le_localizationAt _ M (rootOfUnity_mem_otv y hm hchi)) h

theorem kummerNormalisationGraded : KummerNormalisationGraded.{u} := by
  intro k K L _ _ _ _ _ _ _ _ y r m G n ζ Ot M hH
  obtain ⟨hS, hW, hnorm⟩ := hH
  obtain rfl := eq_otv_of_kummerRootData hS
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  have H : IsKummerGradingDatum m n (inertiaSubgroup y M) (baseRingInExtension (L := L) y) := hyp_of_normalised_partOfRegularParametersAt hS hW (fun a ha => (hnorm a).2 ha)
  obtain ⟨-, hFin⟩ := isGalois_of_kummerRootData hS
  haveI := hFin
  haveI : Fintype (inertiaSubgroup y M) := Fintype.ofFinite _
  refine ⟨fun h hh => ?_, base_mem_normalisationInKummerField_iff hS, fun c a => ?_⟩
  · classical
    letI := instFintypeKummerGradingGroup H
    let rep : KummerGradingGroup H.ne_zero (inertiaSubgroup y M) → (Fin r → ℤ) := fun χ => χ.down.out
    have hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero (inertiaSubgroup y M)) = χ.down :=
      fun χ => QuotientAddGroup.out_eq' χ.down
    have hinj : Function.Injective rep := by
      intro χ ψ h
      have := hrep χ
      rw [h, hrep ψ] at this
      exact ULift.ext this.symm
    obtain ⟨hhom, hsum⟩ := sum_characterProjector_eq H hrep ⟨h, hh⟩
    refine ⟨Finset.univ.image rep, fun a => characterProjector n (inertiaSubgroup y M) a h, fun a ha => ?_, ?_⟩
    · obtain ⟨χ, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨characterProjector_mem_kummerIntegralClosure H hrep ⟨h, hh⟩ χ, hhom χ⟩
    · rw [Finset.sum_image fun χ _ ψ _ h => hinj h]
      exact hsum.symm
  · simp only [monomialCoefficients, Set.mem_ofPred_eq]
    rw [laurentMonomial_neg hn0, div_inv_eq_mul]
    exact mul_laurentMonomial_mem_normalisationInKummerField_iff hS hW c a

theorem kummerNormalisationLocal : KummerNormalisationLocal.{u} := by
  intro k K L _ _ _ _ _ _ _ _ y r m G n ζ Ot M hH
  obtain ⟨hS, hW, hnorm⟩ := hH
  obtain rfl := eq_otv_of_kummerRootData hS
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  have H : IsKummerGradingDatum m n (inertiaSubgroup y M) (baseRingInExtension (L := L) y) := hyp_of_normalised_partOfRegularParametersAt hS hW (fun a ha => (hnorm a).2 ha)
  have HT := isInertiaOverring_of_partOfRegularParametersAt hS hW
  have hOn := baseRingInExtension_integrallyClosed_of_kummerRootData hS
  obtain ⟨-, hFin⟩ := isGalois_of_kummerRootData hS
  haveI := hFin
  haveI : Fintype (inertiaSubgroup y M) := Fintype.ofFinite _
  have hyloc : IsLocalRing y := hS.1
  haveI : IsLocalRing (baseRingInExtension (L := L) y) := (subalgebraInExtensionEquiv (L := L) y).toRingEquiv.isLocalRing
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  classical
  let rep : KummerGradingGroup H.ne_zero (inertiaSubgroup y M) → (Fin r → ℤ) := fun χ => χ.down.out
  have hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero (inertiaSubgroup y M)) = χ.down :=
    fun χ => QuotientAddGroup.out_eq' χ.down
  haveI hloc : IsLocalRing (normalisationInKummerField y n) := isLocalRing_kummerIntegralClosure H hrep hOn HT
  refine ⟨hloc, fun h hh => ?_, fun g hg => ?_, fun c a ha hmem => ?_⟩
  · letI := kummerGradedRing H hrep
    haveI := isLocalRing_kummerGradingPiece_zero H hrep hOn
    obtain ⟨z, hz⟩ := exists_degreeZero_sub_mem_maximalIdeal (hasNonunitHomogeneousPowers_kummerGradedRing H hrep HT)
      (⟨h, hh⟩ : kummerIntegralClosure K (baseRingInExtension (L := L) y) n)
    have hz0 : (((z : kummerIntegralClosure K (baseRingInExtension (L := L) y) n) : L)) ∈ baseRingInExtension (L := L) y := (mem_kummerGradingPiece_zero_iff H hrep hOn _).1 z.2
    obtain ⟨g, hg, hgz⟩ := mem_baseRingInExtension.1 hz0
    refine ⟨g, hg, ?_⟩
    haveI : IsLocalRing (kummerIntegralClosure K (baseRingInExtension (L := L) y) n) := hloc
    have hnu := (isNonunitIn_iff_not_isUnit (kummerIntegralClosure K (baseRingInExtension (L := L) y) n) _).2 ((IsLocalRing.mem_maximalIdeal _).1 hz)
    rw [SetLike.GradeZero.algebraMap_apply] at hnu
    have e2 : (((⟨h, hh⟩ : kummerIntegralClosure K (baseRingInExtension (L := L) y) n) - (z : kummerIntegralClosure K (baseRingInExtension (L := L) y) n) :
        kummerIntegralClosure K (baseRingInExtension (L := L) y) n) : L) = h - algebraMap K L g := by
      rw [Subalgebra.coe_sub, hgz]
    rw [e2] at hnu
    exact hnu
  · have e : ∀ x : K, (algebraMap K L x)⁻¹ = algebraMap K L x⁻¹ := fun x => (map_inv₀ _ x).symm
    simp only [IsNonunitIn, e, map_eq_zero_iff _ (algebraMap K L).injective, SetLike.mem_coe]
    rw [base_mem_normalisationInKummerField_iff hS]
  · by_contra hc
    simp only [IsNonunitIn, not_or, not_not] at hc
    obtain ⟨h0, hinv⟩ := hc
    apply ha
    have hmem' : algebraMap K L c * kummerMonomial n a ∈ (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M).toSubring := HT.kummerIntegralClosure_le hmem
    have := kummerMonomial_unit_mem_of_inertia m hn0 H.pow_mem_range (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M).toSubring (natCast_inv_mem_subalgebra _)
      (Nat.cast_ne_zero.mpr (by have := H.one_le; omega)) HT.hμ (inertiaSubgroup y M) HT.inertia_sub_hasNoInverseIn c a hmem'
      _ (HT.kummerIntegralClosure_le hinv) (mul_inv_cancel₀ h0)
    exact fun σ hσ => this σ hσ

end main

end Foliation.AllRanks.Local.GradedData
