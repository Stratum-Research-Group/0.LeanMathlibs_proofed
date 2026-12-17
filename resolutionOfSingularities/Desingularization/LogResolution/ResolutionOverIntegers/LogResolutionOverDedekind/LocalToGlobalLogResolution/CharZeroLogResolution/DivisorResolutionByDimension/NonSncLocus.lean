import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.SncBoundaryStrictTransform
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

namespace SncBoundaryOfRegularSubscheme

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem le_of_add_one_le_natCast_succ (a : WithBot ℕ∞) (d : ℕ) (h : a + 1 ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) : a ≤ (d : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe n =>
    have h1 : ((n + 1 : ℕ∞) : WithBot ℕ∞) ≤ (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := h
    rw [WithBot.coe_le_coe] at h1
    have h2 : n ≤ (d : ℕ∞) := by
      induction n using ENat.recTopCoe with
      | top => simp at h1
      | coe m =>
        norm_cast at h1 ⊢
        omega
    exact WithBot.coe_le_coe.2 h2

theorem isClosed_nonSimpleNormalCrossingsLocus {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] {ι : Type} [Finite ι] (M : ι → X.IdealSheafData)
    (hM : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i)) : IsClosed (nonSimpleNormalCrossingsLocus M []) := by
  have h := isOpenSncBoundaryLocus k X p ι M [] hM (by simp)
  rw [← isOpen_compl_iff]
  convert h using 1
  ext x
  simp [nonSimpleNormalCrossingsLocus]

theorem exists_isReachableByAdmissibleBlowups_isSimpleNormalCrossingsBoundaryAt (d : ℕ) (hT : SncResolutionOfDivisorsInDimLe.{u} d) (hPR : PushForwardAdmissibleSequence.{u}) (hS : SncIffRestrictionSnc.{u}) (hSub : SncBoundaryOfDivisorsOfMembers.{u})
    {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}} (q : W ⟶ Spec (CommRingCat.of k)) [Smooth q]
    [LocallyOfFiniteType q] [QuasiCompact q]
    (hdim : ∀ x : W, ringKrullDim (W.presheaf.stalk x) ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (P : W.IdealSheafData) (hP : IsReducedPrimeDivisor P) (hreg : ∀ x, IsSimpleNormalCrossingsBoundaryAt (fun _ : Unit => P) [] x)
    {κ : Type} [Finite κ] (C : κ → W.IdealSheafData) (hC : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (C j))
    (hn : ∀ j, ¬ (P.support : Set W) ⊆ (C j).support) (Zc : Set W)
    (hoff : ∀ w, w ∉ Zc → IsSimpleNormalCrossingsBoundaryAt (Sum.elim (fun _ : Unit => P) C) [] w) (hPZ : ¬ (P.support : Set W) ⊆ Zc) :
    ∃ (Z' : Set W) (t : BlowupSequenceState W κ), IsClosed Z' ∧ Z' ⊆ Zc ∧ IsReachableByAdmissibleBlowups q Z' (BlowupSequenceState.initial C []) t ∧
      ∀ N : κ → t.W.IdealSheafData, (∀ c, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (N c)) → (∀ c, t.M c ≤ N c) →
        (∀ c, ¬ ((strictTransformReduced t.π Z' P).support : Set t.W) ⊆ (N c).support) → IsReducedPrimeDivisor (strictTransformReduced t.π Z' P) →
        ∀ w ∈ ((strictTransformReduced t.π Z' P).support : Set t.W), IsSimpleNormalCrossingsBoundaryAt (Sum.elim (fun _ : Unit => strictTransformReduced t.π Z' P) N) [] w := by
  have hW : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian q
  have hY := fun y : P.subscheme => isRegularLocalRing_stalk_subscheme_of_isSimpleNormalCrossingsBoundaryAt P y (hreg _)
  have i1 : LocallyOfFiniteType (P.subschemeι ≫ q) := inferInstance
  have i2 : QuasiCompact (P.subschemeι ≫ q) := inferInstance
  have i3 : Smooth (P.subschemeι ≫ q) := smoothOfRegularOfCharZero k _ _ (fun y => (hY y).1)
  have hYn : IsLocallyNoetherian P.subscheme := LocallyOfFiniteType.isLocallyNoetherian (P.subschemeι ≫ q)
  have hYd : ∀ y : P.subscheme, ringKrullDim (P.subscheme.presheaf.stalk y) ≤ (d : WithBot ℕ∞) := by
    intro y
    have h2 := hdim (P.subschemeι.base y)
    rw [← (hY y).2] at h2
    exact le_of_add_one_le_natCast_succ _ d h2
  have hCt : ∀ c, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((C c).comap P.subschemeι) := fun c =>
    (isInvertibleAt_iff_isEffectiveCartier P.subscheme _).1 (fun y => isInvertibleAt_comap_subschemeι P (C c) hP.2.2 (hC c) (hn c) y (by
      have := (hY y).1
      exact IsRegularLocalRing.isDomain _))
  obtain ⟨tt, htt, hsnc⟩ := hT k P.subscheme (P.subschemeι ≫ q) hYd κ _ hCt
  have hZt : IsClosed (nonSimpleNormalCrossingsLocus (fun c => (C c).comap P.subschemeι) []) := isClosed_nonSimpleNormalCrossingsLocus (P.subschemeι ≫ q) _ hCt
  have hZ'c : IsClosed (P.subschemeι.base '' nonSimpleNormalCrossingsLocus (fun c => (C c).comap P.subschemeι) []) :=
    P.subschemeι.isClosedEmbedding.isClosedMap _ hZt
  have hZ' : P.subschemeι.base '' nonSimpleNormalCrossingsLocus (fun c => (C c).comap P.subschemeι) [] ⊆ Zc := by
    rintro _ ⟨y, hy, rfl⟩
    by_contra hc
    exact hy ((hS W P hP.1 hreg κ C hC hn y).1 (hoff _ hc))
  have hPZ' : ¬ (P.support : Set W) ⊆ P.subschemeι.base '' nonSimpleNormalCrossingsLocus (fun c => (C c).comap P.subschemeι) [] :=
    fun h => hPZ (h.trans hZ')
  obtain ⟨t, j, ht, hj, -, hrange, hcomap, -⟩ := hPR k W q P hP hreg κ C hC hn _ _ hZ'c subset_rfl hPZ' tt htt
  refine ⟨_, t, hZ'c, hZ', ht, ?_⟩
  intro N hN hle hnN hP₂ w hw
  obtain ⟨s1, s2, s3, -⟩ := admissibleSequenceSmooth k W q _ κ C [] t ht
  obtain ⟨r1, r2, r3, -⟩ := admissibleSequenceSmooth k P.subscheme (P.subschemeι ≫ q) _ κ _ [] tt htt
  have hWn : IsLocallyNoetherian t.W := LocallyOfFiniteType.isLocallyNoetherian (t.π ≫ q)
  have hTn : IsLocallyNoetherian tt.W := LocallyOfFiniteType.isLocallyNoetherian (tt.π ≫ P.subschemeι ≫ q)
  have hTreg : ∀ y, IsRegularLocalRing (tt.W.presheaf.stalk y) :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth (tt.π ≫ P.subschemeι ≫ q)
  have hTred : IsReduced tt.W := by
    have : ∀ y, _root_.IsReduced (tt.W.presheaf.stalk y) := fun y => by
      have := hTreg y
      have := IsRegularLocalRing.isDomain (tt.W.presheaf.stalk y)
      infer_instance
    exact isReduced_of_isReduced_stalk tt.W
  obtain ⟨e, he, hej⟩ := exists_isIso_subscheme_of_isClosedImmersion j _ hP₂.2.1 hrange
  subst hej
  have hst : ∀ y, IsIso (e.stalkMap y) := fun y => inferInstance
  have hY₂ : ∀ y₂, IsRegularLocalRing ((strictTransformReduced t.π (P.subschemeι.base '' nonSimpleNormalCrossingsLocus (fun c => (C c).comap P.subschemeι) [])
      P).subscheme.presheaf.stalk y₂) := by
    intro y₂
    obtain ⟨y, rfl⟩ := e.surjective y₂
    have := hTreg y
    exact IsRegularLocalRing.of_ringEquiv (asIso (e.stalkMap y)).commRingCatIsoToRingEquiv.symm
  have hreg₂ := fun x => isSimpleNormalCrossingsBoundaryAt_of_isRegular_subscheme _ hP₂.1 x (Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth (t.π ≫ q) x) hY₂
  obtain ⟨y, rfl⟩ : w ∈ Set.range (e ≫ Scheme.IdealSheafData.subschemeι _).base := by
    rw [hrange]; exact hw
  have hN' : ∀ c, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((N c).comap (e ≫ Scheme.IdealSheafData.subschemeι _)) := fun c =>
    (isInvertibleAt_iff_isEffectiveCartier tt.W _).1 (fun y' => by
      rw [Scheme.IdealSheafData.comap_comp]
      refine ((isSncAt_iff_of_isIso_stalkMap _ _ e y' (hst y')).2 _).2 (isInvertibleAt_comap_subschemeι _ (N c) hP₂.2.2 (hN c) (hnN c) (e.base y') ?_)
      have := hY₂ (e.base y')
      exact IsRegularLocalRing.isDomain _)
  have h1 : IsSimpleNormalCrossingsBoundaryAt (fun c => (N c).comap (e ≫ Scheme.IdealSheafData.subschemeι _)) [] y :=
    hSub tt.W κ κ tt.M tt.Ex _ Sum.inl Sum.inl_injective hN' (fun c => by
      change tt.M c ≤ _
      rw [← hcomap c]
      exact Scheme.IdealSheafData.comap_mono _ (hle c)) y (hsnc y)
  have h2 : IsSimpleNormalCrossingsBoundaryAt (fun c => (N c).comap (Scheme.IdealSheafData.subschemeι _)) [] (e.base y) := by
    refine (isSimpleNormalCrossingsBoundaryAt_comap_iff_of_isIso_stalkMap e y (hst y) _).1 ?_
    simpa only [Scheme.IdealSheafData.comap_comp] using h1
  exact (hS t.W _ hP₂.1 hreg₂ κ N hN hnN (e.base y)).2 h2

end SncBoundaryOfRegularSubscheme

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
