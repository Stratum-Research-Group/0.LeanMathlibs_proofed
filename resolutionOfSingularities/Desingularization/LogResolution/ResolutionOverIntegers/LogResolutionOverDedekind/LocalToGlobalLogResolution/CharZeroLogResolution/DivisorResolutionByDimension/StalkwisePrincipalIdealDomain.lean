import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.IdealBlowupSequenceBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.ComponentLogResolutionEqualChar
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.UniqueFactorizationOfRegularRing
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace StalkwisePrincipalCenter

theorem isInvertibleIdeal_of_isInvertibleIdeal_map_localization {B L : Type u} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B] [CommRing L] [Algebra B L]
    (Q : Ideal B) [hQ : Q.IsPrime] [IsLocalization.AtPrime L Q] (h : IsInvertibleIdeal L (Q.map (algebraMap B L))) : IsInvertibleIdeal B Q := by
  obtain ⟨a, ha, hQa⟩ := h
  have hdomL : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L Q.primeCompl_le_nonZeroDivisors
  have hQtop : Q.map (algebraMap B L) ≠ ⊤ :=
    (IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl L Q hQ
      (Set.disjoint_left.2 fun x hx hx' => hx hx')).ne_top
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    rw [Ideal.map_bot] at hQa
    have : a = 0 := Ideal.span_singleton_eq_bot.1 hQa.symm
    exact nonZeroDivisors.ne_zero ha this
  obtain ⟨π, hπQ, hπ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQ hQ0
  have hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  have hPQ : Ideal.span {π} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hπQ
  have hdisj : Disjoint (Q.primeCompl : Set B) (Ideal.span {π} : Ideal B) :=
    Set.disjoint_left.2 fun x hx hx' => hx (hPQ hx')
  have hPL := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl L _ hP hdisj
  have hπL : algebraMap B L π ∈ Ideal.span {a} := hQa ▸ Ideal.mem_map_of_mem _ hπQ
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hπL
  have hπ0 : algebraMap B L π ≠ 0 := by
    intro h0
    exact hπ.ne_zero ((IsLocalization.injective L Q.primeCompl_le_nonZeroDivisors) (h0.trans (map_zero _).symm))
  have hmem : w * a ∈ (Ideal.span {π}).map (algebraMap B L) := by
    rw [hw]; exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self π)
  have haP : a ∈ (Ideal.span {π}).map (algebraMap B L) := by
    rcases hPL.mem_or_mem hmem with h1 | h1
    · exfalso
      rw [Ideal.map_span, Set.image_singleton] at h1
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
      have h2 : (c * a - 1) * algebraMap B L π = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero]
        calc c * a * algebraMap B L π = (c * algebraMap B L π) * a := by ring
          _ = algebraMap B L π := by rw [hc, hw]
      have h3 : c * a = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hπ0)
      apply hQtop
      rw [hQa, Ideal.span_singleton_eq_top]
      exact IsUnit.of_mul_eq_one c (by rw [mul_comm]; exact h3)
    · exact h1
  have hle : Q.map (algebraMap B L) ≤ (Ideal.span {π}).map (algebraMap B L) := by
    rw [hQa]; exact (Ideal.span_singleton_le_iff_mem _).2 haP
  have hQP : Q ≤ Ideal.span {π} := by
    have h1 := Ideal.comap_mono (f := algebraMap B L) hle
    have e1 : Ideal.comap (algebraMap B L) (Q.map (algebraMap B L)) = Q :=
      IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl L hQ (Set.disjoint_left.2 fun x hx hx' => hx hx')
    have e2 : Ideal.comap (algebraMap B L) ((Ideal.span {π}).map (algebraMap B L)) = Ideal.span {π} :=
      IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl L hP hdisj
    rwa [e1, e2] at h1
  exact ⟨π, mem_nonZeroDivisors_of_ne_zero hπ.ne_zero, le_antisymm hQP hPQ⟩

theorem isLocalization_atPrime_of_eq {B L : Type u} [CommRing B] [CommRing L] [Algebra B L] {Q Q' : Ideal B} (e : Q = Q') [hQ : Q.IsPrime]
    [hQ' : Q'.IsPrime] (h : IsLocalization.AtPrime L Q') : IsLocalization.AtPrime L Q := by
  subst e; exact h

theorem isInvertibleAt_of_isPrime_of_not_le {Y : Scheme.{u}} (C H : Y.IdealSheafData) (y : Y) (hreg : IsRegularLocalRing (Y.presheaf.stalk y))
    (hprime : (stalkIdeal C y).IsPrime) (hH : ¬ stalkIdeal H y ≤ stalkIdeal C y)
    (hA : ∀ t : Y, t ∉ H.support → IsInvertibleAt C t) : IsInvertibleAt C y := by
  obtain ⟨t, h, e⟩ := existsGeneralizationOfPrimeStalk Y y (stalkIdeal C y)
  have hloc := stalkIsLocalizationOfGeneralization Y t y h
  have hdom := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (Y.presheaf.stalk y)).1
  have hufd := (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (Y.presheaf.stalk y)).2
  let _ : Algebra (Y.presheaf.stalk y) (Y.presheaf.stalk t) := (Y.presheaf.stalkSpecializes h).hom.toAlgebra
  have hloc' : IsLocalization.AtPrime (Y.presheaf.stalk t) (stalkIdeal C y) := isLocalization_atPrime_of_eq e hloc
  have ht : t ∉ H.support := by
    intro hts
    apply (memSupportIffStalkIdealNeTop Y H t).1 hts
    obtain ⟨f, hf, hfC⟩ := SetLike.not_le_iff_exists.1 hH
    rw [stalkIdealGeneralizationEqMap Y H t y h]
    rw [e, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hfC
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) hfC
  have h1 := hA t ht
  unfold IsInvertibleAt at h1 ⊢
  rw [stalkIdealGeneralizationEqMap Y C t y h] at h1
  exact isInvertibleIdeal_of_isInvertibleIdeal_map_localization (L := Y.presheaf.stalk t) (stalkIdeal C y) h1

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.PrincipalizationInvariant in
theorem ideal_eq_top_of_eq_top {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData}
    {E : List X.IdealSheafData} (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I E) (hI : I = ⊤) :
    ∀ i, i ≤ s.toSequenceOfBlowups.length → s.ideal i = ⊤ := by
  intro i
  induction i with
  | zero => intro _; subst hI; rw [s.ideal_zero, Scheme.IdealSheafData.comap_top]
  | succ i ih =>
    intro hi
    have h1 := s.ideal_succ i hi
    rw [ih (Nat.le_of_succ_le hi), Scheme.IdealSheafData.comap_top] at h1
    apply PrincipalTransformUniqueness.ext_of_stalkIdeal_eq
    intro x
    have h2 := congrArg (fun J => stalkIdeal J x) h1
    simp only [stalkIdeal_mul, stalkIdeal_top] at h2
    rw [stalkIdeal_top]
    exact eq_top_iff.2 (h2 ▸ Ideal.mul_le_right)

theorem center_eq_top_of_ideal_eq_top {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData}
    {E : List X.IdealSheafData} (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I E) (hI : I = ⊤) (i : ℕ) (hi : i < s.toSequenceOfBlowups.length) :
    s.toSequenceOfBlowups.center i = ⊤ := by
  have h := s.ideal_vanishes i hi
  rw [ideal_eq_top_of_eq_top s hI i hi.le] at h
  exact top_le_iff.1 h

def IsStalkwisePrincipalIdealDomain (Y : Scheme.{u}) : Prop := ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsPrincipalIdealRing (Y.presheaf.stalk y)

theorem stalkMap_injective_of_isIso {Y' Y : Scheme.{u}} (f : Y' ⟶ Y) [IsIso f] (y' : Y') :
    Function.Injective (f.stalkMap y').hom :=
  (asIso (f.stalkMap y')).commRingCatIsoToRingEquiv.injective

theorem isStalkwisePrincipalIdealDomain_of_isIso {Y' Y : Scheme.{u}} (f : Y' ⟶ Y) [IsIso f] (h : IsStalkwisePrincipalIdealDomain Y) : IsStalkwisePrincipalIdealDomain Y' := by
  intro y'
  let e : Y.presheaf.stalk (f.base y') ≃+* Y'.presheaf.stalk y' := (asIso (f.stalkMap y')).commRingCatIsoToRingEquiv
  obtain ⟨h1, h2⟩ := h (f.base y')
  exact ⟨e.symm.toMulEquiv.isDomain _, IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective⟩

theorem isInvertibleAt_of_isStalkwisePrincipalIdealDomain {Y : Scheme.{u}} (hY : IsStalkwisePrincipalIdealDomain Y) (J : Y.IdealSheafData) (y : Y) (hJ : stalkIdeal J y ≠ ⊥) : IsInvertibleAt J y := by
  obtain ⟨h1, h2⟩ := hY y
  obtain ⟨a, ha⟩ := (h2.principal (stalkIdeal J y)).principal
  refine ⟨a, mem_nonZeroDivisors_of_ne_zero ?_, ha⟩
  rintro rfl
  apply hJ
  rw [ha]
  exact Ideal.span_singleton_eq_bot.2 rfl

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.PrincipalizationInvariant in
theorem isStalkwisePrincipalIdealDomain_and_stalkIdeal_ne_bot {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData}
    {E : List X.IdealSheafData} (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I E) [IsNoetherian X] (hX : IsStalkwisePrincipalIdealDomain X)
    (hI : ∀ x, stalkIdeal I x ≠ ⊥) :
    ∀ i, i ≤ s.toSequenceOfBlowups.length → IsStalkwisePrincipalIdealDomain (s.toSequenceOfBlowups.schemeAt i) ∧ ∀ y, stalkIdeal (s.ideal i) y ≠ ⊥ := by
  intro i
  induction i with
  | zero =>
    intro _
    have hiso : IsIso (s.toSequenceOfBlowups.projectionToBase 0) := by rw [s.toSequenceOfBlowups.projectionToBase_zero]; infer_instance
    refine ⟨isStalkwisePrincipalIdealDomain_of_isIso (s.toSequenceOfBlowups.projectionToBase 0) hX, fun y h0 => ?_⟩
    rw [s.ideal_zero, stalkIdeal_comap, Ideal.map_eq_bot_iff_of_injective (stalkMap_injective_of_isIso _ y)] at h0
    exact hI _ h0
  | succ i ih =>
    intro hi
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hi)
    have hc : ∀ y, IsInvertibleAt (s.toSequenceOfBlowups.center i) y := fun y =>
      isInvertibleAt_of_isStalkwisePrincipalIdealDomain ih1 _ y (ne_bot_of_le_ne_bot (ih2 y) (stalkIdeal_mono (s.ideal_vanishes i hi) y))
    have hN := s.isNoetherian_schemeAt i (Nat.le_of_succ_le hi)
    have hiso : IsIso (s.toSequenceOfBlowups.transitionMapSucc i) :=
      (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism i hi).isIso_of_isLocallyGeneratedByNonZeroDivisor ((isInvertibleAt_iff_isEffectiveCartier _ _).1 hc)
    refine ⟨isStalkwisePrincipalIdealDomain_of_isIso (s.toSequenceOfBlowups.transitionMapSucc i) ih1, fun y h0 => ?_⟩
    have h2 := congrArg (fun J => stalkIdeal J y) (s.ideal_succ i hi)
    simp only [stalkIdeal_mul, h0, Ideal.mul_bot, stalkIdeal_comap] at h2
    exact ih2 _ ((Ideal.map_eq_bot_iff_of_injective (stalkMap_injective_of_isIso _ y)).1 h2.symm)

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.PrincipalizationInvariant in
theorem center_isLocallyGeneratedByNonZeroDivisor_of_isStalkwisePID {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData}
    {E : List X.IdealSheafData} (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I E) [IsNoetherian X] (hX : IsStalkwisePrincipalIdealDomain X)
    (hI : ∀ x, stalkIdeal I x ≠ ⊥) (i : ℕ) (hi : i < s.toSequenceOfBlowups.length) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (s.toSequenceOfBlowups.center i) := by
  obtain ⟨ih1, ih2⟩ := isStalkwisePrincipalIdealDomain_and_stalkIdeal_ne_bot s hX hI i hi.le
  have hN := s.isNoetherian_schemeAt i hi.le
  exact (isInvertibleAt_iff_isEffectiveCartier _ _).1 fun y =>
    isInvertibleAt_of_isStalkwisePrincipalIdealDomain ih1 _ y (ne_bot_of_le_ne_bot (ih2 y) (stalkIdeal_mono (s.ideal_vanishes i hi) y))

theorem center_isLocallyGeneratedByNonZeroDivisor_of_flat {X X' : Scheme.{u}} (φ : X' ⟶ X) [Flat φ] {s' : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'} {s : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X}
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ s' s) (hc : ∀ i, i < s.length → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (s.center i)) :
    ∀ j, j < s'.length → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (s'.center j) := by
  obtain ⟨r, e, h1, -, -, -, -, -, h7⟩ := h
  intro j hj
  rw [h7 j hj]
  exact Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.isLocallyGeneratedByNonZeroDivisor_comap_of_flat (hc _ (h1 j hj)) _

theorem comap_center_isLocallyGeneratedByNonZeroDivisor_of_isPullback {X X' : Scheme.{u}} (φ : X' ⟶ X) {s' : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'} {s : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X}
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ s' s) (hc : ∀ j, j < s'.length → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (s'.center j)) :
    ∀ i, i < s.length → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((s.center i).comap (pullback.snd φ (s.projectionToBase i))) := by
  obtain ⟨r, e, -, -, -, h4, -, -, h7⟩ := h
  intro i hi
  by_cases hne : ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.projectionToBase i))).support
  · obtain ⟨j, hj, rfl⟩ := (h4 i hi).1 hne
    have h8 := hc j hj
    rw [h7 j hj, Scheme.IdealSheafData.comap_comp] at h8
    have h9 := h8.comap_iso (e j hj.le).symm
    rwa [← Scheme.IdealSheafData.comap_comp, Iso.symm_hom, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id] at h9
  · have h0 : (s.center i).comap (pullback.snd φ (s.projectionToBase i)) = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff]
      refine SetLike.coe_injective (Set.eq_empty_of_forall_notMem fun x hx => hne ⟨x, hx⟩)
    rw [h0]
    exact Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_top _

theorem isInvertibleAt_center_over_range_of_isOpenImmersion {X X' : Scheme.{u}} (φ : X' ⟶ X) [IsOpenImmersion φ] {s' : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'}
    {s : Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X} (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ s' s)
    (hc : ∀ j, j < s'.length → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (s'.center j)) (i : ℕ) (hi : i < s.length) (y : s.schemeAt i)
    (x' : X') (hx : φ.base x' = (s.projectionToBase i).base y) : IsInvertibleAt (s.center i) y := by
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback x' y hx
  have h1 := InvertibleIdealPullback.isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor_comap (pullback.snd φ (s.projectionToBase i)) (s.center i) (comap_center_isLocallyGeneratedByNonZeroDivisor_of_isPullback φ h hc i hi) z
  rwa [hz] at h1

end StalkwisePrincipalCenter

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
