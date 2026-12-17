import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceOffCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.BoundarySupportTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.IrreducibleComponentCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.IrreducibleComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.BlowupMulCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.LogResolutionOfRegularIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsFamilyAtBaseChange
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace IrreducibleStrictTransform

def IsOpenMapNear {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (g : A → B) (a : A) : Prop :=
  ∃ V : Set A, IsOpen V ∧ a ∈ V ∧ ∀ O : Set A, O ⊆ V → IsOpen O → IsOpen (g '' O)

theorem mem_supportUnion {X : Scheme.{u}} (Ex : List X.IdealSheafData) (x : X) :
    x ∈ supportUnion Ex ↔ ∃ D ∈ Ex, x ∈ (D.support : Set X) := by
  unfold supportUnion
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨Ex.get j, List.get_mem _ _, hj⟩
  · rintro ⟨D, hD, hx⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hD
    exact ⟨j, hx⟩

theorem isOpenImmersion_of_isIso_restrict {X X' : Scheme.{u}} (f : X' ⟶ X) (U : X.Opens) [IsIso (f ∣_ U)] :
    IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
  have hcomp : (f ⁻¹ᵁ U).ι ≫ f = (f ∣_ U) ≫ U.ι := (morphismRestrict_ι f U).symm
  rw [hcomp]; infer_instance

theorem isOpen_image_of_isIso_restrict {X X' : Scheme.{u}} (f : X' ⟶ X) (U : X.Opens) [IsIso (f ∣_ U)] (O : Set X')
    (hO : IsOpen O) (hOU : O ⊆ f.base ⁻¹' (U : Set X)) : IsOpen (f.base '' O) := by
  have := isOpenImmersion_of_isIso_restrict f U
  have h1 : f.base '' O = ((f ⁻¹ᵁ U).ι ≫ f).base '' ((f ⁻¹ᵁ U).ι.base ⁻¹' O) := by
    ext x
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact ⟨⟨o, hOU ho⟩, ho, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨(f ⁻¹ᵁ U).ι.base o, ho, rfl⟩
  rw [h1]
  exact ((f ⁻¹ᵁ U).ι ≫ f).isOpenEmbedding.isOpenMap _ (hO.preimage (f ⁻¹ᵁ U).ι.base.hom.continuous)

theorem stalkIdeal_eq_comap_and_isIso_stalkMap_off_exceptional {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) (t : BlowupSequenceState X ι) (h : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t) (i : ι) :
    ∀ w : t.W, (t.π.base w ∉ Z ∨ w ∉ supportUnion t.Ex) →
      stalkIdeal (t.M i) w = stalkIdeal ((M i).comap t.π) w ∧ IsIso (t.π.stalkMap w) ∧ IsOpenMapNear t.π.base w := by
  induction h with
  | refl =>
    intro w _
    refine ⟨?_, ?_, Set.univ, isOpen_univ, trivial, fun O _ hO => ?_⟩
    · show stalkIdeal (M i) w = stalkIdeal ((M i).comap (𝟙 X)) w
      rw [Scheme.IdealSheafData.comap_id]
    · exact ((isIso_iff_isIso_stalkMap (𝟙 X)).mp inferInstance).2 w
    · show IsOpen ((𝟙 X : X ⟶ X).base '' O)
      rw [show (𝟙 X : X ⟶ X).base '' O = O from by ext; simp; exact Iff.rfl]
      exact hO
  | @tail s t _ hst ih =>
    obtain ⟨C, f, hf, -, hC, hπ, hM, Ex', hE, hEx⟩ := hst
    intro w hw
    rw [hπ] at hw ⊢
    rw [hEx] at hw
    have hlast : f.base w ∈ (C.support : Set s.W) → w ∈ supportUnion (Ex' ++ [C.comap f]) := fun hx =>
      (mem_supportUnion _ _).2 ⟨C.comap f, List.mem_append_right _ (List.mem_singleton.mpr rfl),
        (BoundarySupportPreimage.mem_support_comap_iff f C w).mpr hx⟩
    have hfw : f.base w ∉ C.support := by
      rcases hw with hw | hw
      · exact fun hc => hw (hC hc)
      · exact fun hc => hw (hlast hc)
    have hw' : s.π.base (f.base w) ∉ Z ∨ f.base w ∉ supportUnion s.Ex := by
      rcases hw with hw | hw
      · exact Or.inl hw
      · refine Or.inr fun hc => ?_
        obtain ⟨D, hD, hx⟩ := (mem_supportUnion _ _).1 hc
        obtain ⟨D', hD', hR⟩ := BoundarySupportPreimage.exists_related_of_mem_left hE D hD
        rcases BoundarySupportPreimage.mem_support_or_map_mem_center_of_isPrincipalTransform hR hx with h | h
        · exact hw ((mem_supportUnion _ _).2 ⟨D', List.mem_append_left _ hD', h⟩)
        · exact hfw h
    obtain ⟨i1, i2, V, hV, hwV, hop⟩ := ih (f.base w) hw'
    have hiso : IsIso (f ∣_ C.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ f C hf
    refine ⟨?_, ?_, f.base ⁻¹' V ∩ f.base ⁻¹' (C.support.compl : Set s.W),
      (hV.preimage f.base.hom.continuous).inter (C.support.compl.isOpen.preimage f.base.hom.continuous), ⟨hwV, hfw⟩,
      fun O hOV hO => ?_⟩
    · rw [BlowupAwayFromSupport.stalkIdeal_eq_stalkIdeal_comap_of_not_mem_support (hM i) w hfw, ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap, i1, ← ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap,
        ← Scheme.IdealSheafData.comap_comp]
    · have := BlowupAwayFromSupport.isIso_stalkMap_of_not_mem_support hf w hfw
      rw [Scheme.Hom.stalkMap_comp]
      exact IsIso.comp_isIso' i2 this
    · have h1 : (f ≫ s.π).base '' O = s.π.base '' (f.base '' O) := by
        rw [Set.image_image]; rfl
      rw [h1]
      refine hop _ ?_ (isOpen_image_of_isIso_restrict f C.support.compl O hO fun o ho => (hOV ho).2)
      rintro _ ⟨o, ho, rfl⟩
      exact (hOV ho).1

theorem isLocallyGeneratedByNonZeroDivisor_memberTransforms {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) {ι : Type} (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (t : BlowupSequenceState X ι) (h : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t) (i : ι) (hi : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i)) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (t.M i) := by
  induction h with
  | refl => exact hi
  | @tail s t hs hst ih =>
    obtain ⟨-, hft, -, -⟩ := admissibleSequenceSmooth k X p Z ι M Ex t (hs.tail hst)
    have : IsLocallyNoetherian t.W := LocallyOfFiniteType.isLocallyNoetherian (t.π ≫ p)
    obtain ⟨C, f, hf, -, -, -, hTM, -⟩ := hst
    exact PrincipalTransformCartier.isLocallyGeneratedByNonZeroDivisor_of_isPrincipalTransform f C _ _ hf ih (hTM i)

theorem mem_closure_preimage_diff_of_isOpenMapNear {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (g : A → B) (a : A)
    (h : IsOpenMapNear g a) (Y Z : Set B) (hY : IsPreirreducible Y) (hZ : IsClosed Z) (hne : ¬ Y ⊆ Z) (a' : A) (ha' : a' ⤳ a)
    (hm : g a' ∈ Y) : a' ∈ closure (g ⁻¹' (Y \ Z)) := by
  obtain ⟨V, hV, haV, hop⟩ := h
  have ha'V : a' ∈ V := ha'.mem_open hV haV
  obtain ⟨y, hyY, hyZ⟩ := Set.not_subset.1 hne
  rw [mem_closure_iff]
  intro O hO ha'O
  obtain ⟨x, hxY, ⟨o, ho, rfl⟩, hxZ⟩ := hY (g '' (O ∩ V)) Zᶜ (hop _ Set.inter_subset_right (hO.inter hV)) hZ.isOpen_compl
    ⟨g a', hm, a', ⟨ha'O, ha'V⟩, rfl⟩ ⟨y, hyY, hyZ⟩
  exact ⟨o, ho.1, hxY, hxZ⟩

theorem isIrreducible_diff_of_not_subset {B : Type u} [TopologicalSpace B] (Y Z : Set B) (hY : IsIrreducible Y) (hYc : IsClosed Y) (hZ : IsClosed Z)
    (hne : ¬ Y ⊆ Z) : IsIrreducible (Y \ Z) := by
  obtain ⟨y, hyY, hyZ⟩ := Set.not_subset.1 hne
  have hcl : Y ⊆ closure (Y ∩ Zᶜ) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen hY.2 hZ.isOpen_compl ⟨y, hyY, hyZ⟩
  rw [← isIrreducible_iff_closure]
  have : closure (Y \ Z) = Y := subset_antisymm (closure_minimal Set.sdiff_subset hYc) hcl
  rw [this]
  exact hY

theorem isIrreducible_preimage_diff_of_isBlowupAlongIdealSheaf {W X : Scheme.{u}} (π : W ⟶ X) (a : X.IdealSheafData) (ha : Desingularization.Blowup.IsBlowupAlongIdealSheaf π a) (Y Z : Set X)
    (haZ : (a.support : Set X) ⊆ Z) (hY : IsIrreducible Y) (hYc : IsClosed Y) (hZ : IsClosed Z) (hne : ¬ Y ⊆ Z) :
    IsIrreducible (π.base ⁻¹' (Y \ Z)) := by
  let U : X.Opens := a.support.compl
  have hiso : IsIso (π ∣_ U) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ π a ha
  have himm := isOpenImmersion_of_isIso_restrict π U
  have hcomp : (π ⁻¹ᵁ U).ι ≫ π = (π ∣_ U) ≫ U.ι :=
    (morphismRestrict_ι π U).symm
  have hD := isIrreducible_diff_of_not_subset Y Z hY hYc hZ hne
  have h1 : π.base ⁻¹' (Y \ Z) =
      (π ⁻¹ᵁ U).ι.base '' (((π ⁻¹ᵁ U).ι ≫ π).base ⁻¹' (Y \ Z)) := by
    ext w
    constructor
    · intro hw
      exact ⟨⟨w, fun hc => hw.2 (haZ hc)⟩, hw, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      exact ho
  rw [h1]
  refine IsIrreducible.image ⟨?_, hD.2.preimage ((π ⁻¹ᵁ U).ι ≫ π).isOpenEmbedding⟩ _
    (π ⁻¹ᵁ U).ι.base.hom.continuous.continuousOn
  obtain ⟨y, hy⟩ := hD.1
  obtain ⟨o, ho⟩ := (π ∣_ U).surjective ⟨y, fun hc => hy.2 (haZ hc)⟩
  refine ⟨o, ?_⟩
  show ((π ⁻¹ᵁ U).ι ≫ π).base o ∈ Y \ Z
  rw [hcomp]
  show U.ι.base ((π ∣_ U).base o) ∈ Y \ Z
  rw [ho]
  exact hy

theorem radical_map_ringEquiv_of_radical_eq {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    (hI : I.radical = I) : (I.map (e : R →+* S)).radical = I.map (e : R →+* S) := by
  rw [Ideal.map_comap_of_equiv, ← Ideal.comap_radical, hI]

theorem stalkIdeal_comap_vanishingIdeal_eq_of_isIso_stalkMap {W X : Scheme.{u}} (π : W ⟶ X) (B : TopologicalSpace.Closeds X) (w : W)
    (hiso : IsIso (π.stalkMap w)) :
    stalkIdeal ((Scheme.IdealSheafData.vanishingIdeal B).comap π) w =
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds π B)) w := by
  rw [RegularParameterDescent.stalkIdeal_vanishingIdeal_preimageCloseds, ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap]
  exact (radical_map_ringEquiv_of_radical_eq (asIso (π.stalkMap w)).commRingCatIsoToRingEquiv _
    (RegularParameterDescent.stalkIdeal_vanishingIdeal_radical B _)).symm

end IrreducibleStrictTransform

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.IrreducibleStrictTransform in
theorem admissibleSequencePrimeDivisorTransform : AdmissibleSequencePrimeDivisorTransform.{u} := by
  intro k _ _ X p _ _ _ Z hZ ι M Ex t ht i₀ hP hPZ
  obtain ⟨hPc, hPr, hPi⟩ := hP
  obtain ⟨hsm, hft, hqc, -⟩ := admissibleSequenceSmooth k X p Z ι M Ex t ht
  have : IsLocallyNoetherian t.W := LocallyOfFiniteType.isLocallyNoetherian (t.π ≫ p)
  have : CompactSpace t.W := QuasiCompact.compactSpace_of_compactSpace (t.π ≫ p)
  have : IsNoetherian t.W := by constructor
  obtain ⟨a, ha, haZ⟩ := admissibleSequenceIsBlowup k X p Z ι M Ex t ht
  have hoff := stalkIdeal_eq_comap_and_isIso_stalkMap_off_exceptional p Z M Ex t ht i₀
  have hN := isLocallyGeneratedByNonZeroDivisor_memberTransforms p Z M Ex t ht i₀ hPc
  have hcont : Continuous t.π.base := t.π.base.hom.continuous
  obtain ⟨S, hS⟩ : ∃ S : Set t.W, S = t.π.base ⁻¹' (((M i₀).support : Set X) \ Z) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : TopologicalSpace.Closeds t.W, T = ⟨closure S, isClosed_closure⟩ := ⟨_, rfl⟩
  have hTS : (T : Set t.W) = closure S := by rw [hT]; rfl
  have hstr : strictTransformReduced t.π Z (M i₀) = Scheme.IdealSheafData.vanishingIdeal T := by rw [hT, hS]; rfl
  have hsupp : (Scheme.IdealSheafData.vanishingIdeal T).support = T := rfl
  rw [hstr]
  have hSirr : IsIrreducible S := hS ▸ isIrreducible_preimage_diff_of_isBlowupAlongIdealSheaf t.π a ha _ Z haZ hPi (M i₀).support.isClosed hZ hPZ
  have hTirr : IsIrreducible (T : Set t.W) := hTS ▸ hSirr.closure
  have hNS : ∀ w, t.π.base w ∉ Z → (w ∈ ((t.M i₀).support : Set t.W) ↔ w ∈ S) := by
    intro w hw
    have h1 : w ∈ ((t.M i₀).support : Set t.W) ↔ w ∈ (((M i₀).comap t.π).support : Set t.W) := by
      refine (ElkikReduction.memSupportIffStalkIdealNeTop _ _ w).trans (Iff.trans ?_ (ElkikReduction.memSupportIffStalkIdealNeTop _ _ w).symm)
      rw [(hoff w (Or.inl hw)).1]
    rw [h1, BoundarySupportPreimage.mem_support_comap_iff, hS]
    exact ⟨fun h => ⟨h, hw⟩, fun h => h.1⟩
  have hSN : S ⊆ ((t.M i₀).support : Set t.W) := fun w hw => (hNS w (hS ▸ hw : w ∈ t.π.base ⁻¹' (((M i₀).support : Set X) \ Z)).2).2 hw
  have hTN : (T : Set t.W) ⊆ ((t.M i₀).support : Set t.W) := hTS ▸ closure_minimal hSN (t.M i₀).support.isClosed
  obtain ⟨q, V, hV⟩ := existsIrreducibleComponentList t.W ((t.M i₀).support : Set t.W) (t.M i₀).support.isClosed
  obtain ⟨j, hj⟩ : ∃ j, V j = T := by
    have hη : IsGenericPoint hTirr.genericPoint (T : Set t.W) := by
      have := hTirr.isGenericPoint_genericPoint_closure
      rwa [T.isClosed.closure_eq] at this
    have hmem : hTirr.genericPoint ∈ ⋃ j, (V j : Set t.W) := by
      rw [hV.2.1]; exact hTN hη.mem
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hmem
    have h1 : (T : Set t.W) ⊆ V j := by
      rw [← hη.def]
      exact (V j).isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 hj)
    have hVN : (V j : Set t.W) ⊆ ((t.M i₀).support : Set t.W) := by
      rw [← hV.2.1]; exact Set.subset_iUnion (fun j => (V j : Set t.W)) j
    obtain ⟨s, hs⟩ := hSirr.1
    have hsZ : t.π.base s ∉ Z := (hS ▸ hs : s ∈ t.π.base ⁻¹' (((M i₀).support : Set X) \ Z)).2
    have h2 : (V j : Set t.W) ⊆ closure ((V j : Set t.W) ∩ t.π.base ⁻¹' Zᶜ) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen (hV.1 j).2 (hZ.isOpen_compl.preimage hcont)
        ⟨s, h1 (hTS ▸ subset_closure hs), hsZ⟩
    have h3 : (V j : Set t.W) ⊆ T := by
      rw [hTS]
      exact h2.trans (closure_mono fun w hw => (hNS w hw.2).1 (hVN hw.1))
    exact ⟨j, SetLike.coe_injective (subset_antisymm h3 h1)⟩
  have hcart : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Scheme.IdealSheafData.vanishingIdeal T) :=
    hj ▸ isEffectiveCartierOfIrreducibleComponent k t.W (t.π ≫ p) (t.M i₀) hN q V hV j
  have hle : t.M i₀ ≤ Scheme.IdealSheafData.vanishingIdeal T :=
    Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.1 hTN
  obtain ⟨G, hG⟩ := ElkikReduction.exists_eq_mul_of_le_effectiveCartier t.W (t.M i₀) _ hcart hle
  have hst : ∀ w, stalkIdeal (t.M i₀) w =
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) w * stalkIdeal G w := by
    intro w
    rw [← ElkikReduction.InvertibleStalkIdeal.stalkIdeal_mul, ← hG]
  refine ⟨⟨hcart, by rw [hsupp], by rw [hsupp]; exact hTirr⟩, ?_, G, ?_, ?_, hG⟩
  · rw [hsupp]
    obtain ⟨s, hs⟩ := hSirr.1
    exact fun hc => (hS ▸ hs : s ∈ t.π.base ⁻¹' (((M i₀).support : Set X) \ Z)).2 (hc (hTS ▸ subset_closure hs))
  · exact (ElkikReduction.isInvertibleAt_iff_isEffectiveCartier t.W G).1 fun w =>
      PrincipalTransformCartier.isInvertibleIdeal_of_eq_mul _ _ _ (PrincipalTransformCartier.isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor hN w) (Or.inr (PrincipalTransformCartier.isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor hcart w)) (hst w)
  · intro w hw
    by_contra hex
    obtain ⟨o1, o2, o3⟩ := hoff w (Or.inr hex)
    refine (ElkikReduction.memSupportIffStalkIdealNeTop _ G w).1 hw ?_
    have h1 : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) w ≤ stalkIdeal (t.M i₀) w := by
      rw [o1, hPr, stalkIdeal_comap_vanishingIdeal_eq_of_isIso_stalkMap t.π _ w o2]
      intro f hf
      rw [ElkikReduction.memStalkVanishingIdealIff] at hf ⊢
      intro t' ht' hm
      refine hf t' ht' ?_
      show t' ∈ (T : Set t.W)
      rw [hTS, hS]
      exact mem_closure_preimage_diff_of_isOpenMapNear t.π.base w o3 _ Z hPi.2 hZ hPZ t' ht' hm
    have h2 : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) w = stalkIdeal (t.M i₀) w :=
      le_antisymm h1 ((hst w).le.trans Ideal.mul_le_left)
    obtain ⟨e, he, hE⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span hcart w
    have h3 := hst w
    rw [← h2, hE] at h3
    refine (PrincipalTransformUniqueness.eq_of_span_singleton_mul_eq he ?_).symm
    rw [Ideal.mul_top]
    exact h3

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
