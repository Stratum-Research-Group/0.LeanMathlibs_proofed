import Mathlib
import Foliation.AllRanks.Local.Slicing.KummerRenamingEssEtale
import Foliation.AllRanks.Local.Slicing.StronglyGoodIffEssEtaleHolds

universe u

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k : Type u} [Field k] [CharZero k]

set_option maxHeartbeats 2000000 in
theorem kummerRootChangeHasEssEtaleCover : KummerRootChangeHasEssEtaleCover.{u} k := by
  intro E _ _ K A q hE hAlg hAK hfg hic hfrac hq r m G n ups n' hW hn' hups hW' M' hM'
  haveI := hE
  haveI := hAlg
  have hOK : ∀ x ∈ localizationAt A q, x ∈ K := mem_of_mem_localizationAt_of_subset K A q hAK
  have hleAO : A ≤ localizationAt A q := le_localizationAt A q hq
  have hfracO : ∀ x ∈ K, ∃ a ∈ localizationAt A q, ∃ b ∈ localizationAt A q, b ≠ 0 ∧ x = a / b := fun x hx => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
    exact ⟨a, hleAO ha, b, hleAO hb, hb0, rfl⟩
  haveI : IsNoetherianRing (localizationAt A q) := isNoetherianRing_localizationAt A q hq hfg
  haveI : IsIntegrallyClosed (localizationAt A q) := isIntegrallyClosed_localizationAt A q hq hic
  haveI : Algebra.EssFiniteType k (localizationAt A q) := essFiniteType_localizationAt_of_fg A q hq hfg
  have hm : 0 < m := hW.1
  haveI : FiniteDimensional K (kummerField K n' m) := finiteDimensional_Kp K n' hm
  haveI : FiniteDimensional K (kummerField K n m) := finiteDimensional_Kp K n hm
  have hups0 : ∀ i, ups i ≠ 0 := fun i h => (hups i).2.1 (by rw [h, zero_pow hm.ne'])
  set F1 := kummerField K n' m with hF1
  set F2 := kummerField K n m with hF2
  set K3 := F1 ⊔ IntermediateField.adjoin K (Set.range ups) with hK3
  have hμ1 : ∀ z : E, z ^ m = 1 → z ∈ F1 := fun z hz => IntermediateField.subset_adjoin K _ (Or.inr hz)
  have hμ2 : ∀ z : E, z ^ m = 1 → z ∈ F2 := fun z hz => IntermediateField.subset_adjoin K _ (Or.inr hz)
  have hupsK3 : ∀ i, ups i ∈ K3 := fun i =>
    (le_sup_right : IntermediateField.adjoin K (Set.range ups) ≤ K3) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
  have hF13 : F1 ≤ K3 := le_sup_left
  have hF23 : F2 ≤ K3 := by
    rw [hF2, kummerField, IntermediateField.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | hz)
    · have hn'1 : n' i ∈ K3 := hF13 (IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩))
      have e : n i = n' i / ups i := by rw [hn' i]; field_simp [hups0 i]
      rw [e]; exact K3.div_mem hn'1 (hupsK3 i)
    · exact hF13 (hμ1 z hz)
  have hK3_2 : K3 ≤ F2 ⊔ IntermediateField.adjoin K (Set.range ups) := by
    refine sup_le ?_ le_sup_right
    rw [hF1, kummerField, IntermediateField.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | hz)
    · rw [hn' i]
      exact (F2 ⊔ IntermediateField.adjoin K (Set.range ups)).mul_mem
        ((le_sup_right : IntermediateField.adjoin K (Set.range ups) ≤ _) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩))
        ((le_sup_left : F2 ≤ _) (IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)))
    · exact (le_sup_left : F2 ≤ _) (hμ2 z hz)

  letI a1 : Algebra (normalizationIn K (localizationAt A q) F1) (normalizationIn K (localizationAt A q) K3) :=
    (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF13)).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (normalizationIn K (localizationAt A q) F1) (normalizationIn K (localizationAt A q) K3) := isIntegral_normalizationIn_of_le K (localizationAt A q) hOK hF13
  haveI hM'max : (M' : Ideal (normalizationIn K (localizationAt A q) F1)).IsMaximal := hM'
  have hinj1 : Function.Injective (algebraMap (normalizationIn K (localizationAt A q) F1) (normalizationIn K (localizationAt A q) K3)) :=
    Subalgebra.inclusion_injective _
  obtain ⟨M3, hM3, hM3c⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (R := normalizationIn K (localizationAt A q) F1) (S := normalizationIn K (localizationAt A q) K3)
    (M' : Ideal (normalizationIn K (localizationAt A q) F1)) (P_max := hM') (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj1]; exact bot_le)
  have hM3c' : M3.comap (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF13)) = M' := hM3c
  subst hM3c'
  haveI := hM3
  have hU : ∀ (F : IntermediateField K E) (hF : F ≤ K3), ∀ i, ups i ≠ 0 ∧
      ups i ^ m ∈ localizationAt (normalizationIn K (localizationAt A q) F) (M3.comap (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF))) ∧
      (ups i ^ m)⁻¹ ∈ localizationAt (normalizationIn K (localizationAt A q) F) (M3.comap (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF))) := by
    intro F hF i
    have hP : (M3.comap (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF))).IsPrime := Ideal.comap_isPrime _ _
    exact ⟨hups0 i, le_localizationAt _ _ hP (mem_normalizationIn_of_mem K _ hOK F (hups i).1),
      le_localizationAt _ _ hP (mem_normalizationIn_of_mem K _ hOK F (hups i).2.2)⟩
  obtain ⟨h2, hl2, he2⟩ := kummerCover_essentiallyEtale K (localizationAt A q) hOK hfracO F1 K3 hF13 hm (fun z hz => hF13 (hμ1 z hz)) ups hupsK3 le_rfl M3 (hU F1 hF13)
  obtain ⟨h1, hl1, he1⟩ := kummerCover_essentiallyEtale K (localizationAt A q) hOK hfracO F2 K3 hF23 hm (fun z hz => hF23 (hμ2 z hz)) ups hupsK3 hK3_2 M3 (hU F2 hF23)
  letI a2 : Algebra (normalizationIn K (localizationAt A q) F2) (normalizationIn K (localizationAt A q) K3) :=
    (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF23)).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (normalizationIn K (localizationAt A q) F2) (normalizationIn K (localizationAt A q) K3) := isIntegral_normalizationIn_of_le K (localizationAt A q) hOK hF23
  have hMmax : (M3.comap (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF23))).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := normalizationIn K (localizationAt A q) F2) M3

  obtain ⟨hregP, -⟩ := hW'.2.2.2 _ hM'
  have hM3p : M3.IsPrime := hM3.isPrime
  haveI : IsLocalRing (localizationAt (normalizationIn K (localizationAt A q) K3) M3) := isLocalRing_localizationAt _ M3 hM3p
  haveI : IsRegularLocalRing (localizationAt (normalizationIn K (localizationAt A q) F1) (M3.comap (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF13)))) :=
    hregP
  letI aP : Algebra (localizationAt (normalizationIn K (localizationAt A q) F1) (M3.comap (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF13))))
    (localizationAt (normalizationIn K (localizationAt A q) K3) M3) := (Subalgebra.inclusion h2).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap (localizationAt (normalizationIn K (localizationAt A q) F1) (M3.comap (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF13))))
    (localizationAt (normalizationIn K (localizationAt A q) K3) M3)) := ⟨fun a ha => hl2.map_nonunit a ha⟩
  have hreg'' : IsRegularLocalRing (localizationAt (normalizationIn K (localizationAt A q) K3) M3) :=
    (Curves.LocalToGlobal.regularOfLocalIndEtaleOverRegular _ _ (GoodLocus.localIndEtale_of_essentiallyEtale he2)).1

  have hint : ∀ i, IsIntegral (localizationAt A q) (ups i) := fun i => by
    refine IsIntegral.of_pow hm ?_
    have e : ups i ^ m = algebraMap (localizationAt A q) E ⟨ups i ^ m, (hups i).1⟩ := rfl
    rw [e]; exact isIntegral_algebraMap
  have hint' : ∀ i, IsIntegral (localizationAt A q) (ups i)⁻¹ := fun i => by
    refine IsIntegral.of_pow hm ?_
    have e : (ups i)⁻¹ ^ m = algebraMap (localizationAt A q) E ⟨(ups i ^ m)⁻¹, (hups i).2.2⟩ := by
      show (ups i)⁻¹ ^ m = (ups i ^ m)⁻¹; rw [inv_pow]
    rw [e]; exact isIntegral_algebraMap
  have hunits : ∀ i, IsUnitIn (localizationAt (normalizationIn K (localizationAt A q) K3) M3) (ups i) := fun i =>
    ⟨le_localizationAt _ M3 hM3p ((mem_normalizationIn_iff K _ K3).2 ⟨hint i, hupsK3 i⟩), hups0 i,
      le_localizationAt _ M3 hM3p ((mem_normalizationIn_iff K _ K3).2 ⟨hint' i, K3.inv_mem (hupsK3 i)⟩)⟩
  exact ⟨M3.comap (Subalgebra.inclusion (normalizationIn_mono K (localizationAt A q) hF23)), localizationAt (normalizationIn K (localizationAt A q) K3) M3, h1, h2,
    hMmax, hreg'', essFiniteType_localization_normalizationIn K (localizationAt A q) hOK hfracO F2 _ hMmax.isPrime,
    essFiniteType_localization_normalizationIn K (localizationAt A q) hOK hfracO F1 _ (Ideal.comap_isPrime _ _), hl1, he1, hl2, he2, hunits⟩

theorem stronglyGoodRenaming : FreeStronglyGoodOfUnitRescaling.{u} k :=
  stronglyGoodRenaming_of_iffEssEtale_of_kummerCover isFreeStronglyGoodEssEtaleInvariant kummerRootChangeHasEssEtaleCover

end Foliation.AllRanks.Local.Slicing
