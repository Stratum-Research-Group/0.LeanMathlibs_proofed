import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.AdicCompletionComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.LogResolutionCompletion

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution

section
variable {A C : Type u} [CommRing A] [CommRing C] [IsNoetherianRing A] [IsNoetherianRing C]
  {φ : A →+* C} {π : A} (H : IsFlatAdicDenseCoverOfZeroLocus φ π) {S' X : Scheme.{u}} {g : X ⟶ S'} {b' : X ⟶ Spec (CommRingCat.of C)}
  {b : S' ⟶ Spec (CommRingCat.of A)} (hsq : IsPullback g b' b (Spec.map (CommRingCat.ofHom φ)))
  (hS : IsSncIdealFamilyMapIffOfFlat.{u}) (hI : IsInvertibleIdealMapIffOfFlat.{u})

include H hsq hS hI in
theorem hasLogResolution_comap [LocallyOfFiniteType b] {ι : Type} (dd : ι → S'.IdealSheafData) (h : HasLogResolution S' ((idealSheafSpanSingleton π).comap b) dd) :
    HasLogResolution X (((idealSheafSpanSingleton π).comap b).comap g) (comapFamily dd g) := by
  obtain ⟨a, W, ρ, h1, h2, h3, h4⟩ := h
  have := H.flat
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) hsq.flip inferInstance
  have : IsLocallyNoetherian S' := LocallyOfFiniteType.isLocallyNoetherian b
  have : LocallyOfFiniteType b' := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hsq inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian b'
  have : LocallyOfFiniteType ρ := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf h1
  have hq : IsPullback (pullback.fst ρ g) (pullback.snd ρ g ≫ b') (ρ ≫ b) (Spec.map (CommRingCat.ofHom φ)) :=
    ((IsPullback.of_hasPullback ρ g).paste_vert hsq)
  have hE := support_comap_comap_idealSheafSpanSingleton (π := π) hsq
  refine ⟨a.comap g, _, pullback.snd ρ g, BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat h1 g, fun x hx => ?_, fun x hx => ?_,
    fun w hw => ?_⟩
  · rw [support_comap] at hx ⊢
    exact h2 hx
  · by_cases hv : b'.base x ∈ zeroLocus (φ π)
    · exact (isInvertibleAt_comap_iff hI g a x).2 (h3 _ ((isSncAt_comap_iff H hsq hS x hv dd).1 hx))
    · refine isInvertibleAt_of_not_mem_support _ _ fun hx' => hv ?_
      rw [← Set.mem_preimage, ← hE, support_comap]
      rw [support_comap] at hx'
      exact h2 hx'
  · have hw2 : (pullback.snd ρ g ≫ b').base w ∈ zeroLocus (φ π) := by
      rw [← SetLike.mem_coe, hE] at hw; simpa using hw
    have hm : w ∈ (pullback.fst ρ g).base ⁻¹' ((ρ ≫ b).base ⁻¹' zeroLocus π) := by rw [preimage_preimage_zeroLocus_eq hq]; exact hw2
    have e1 : (((idealSheafSpanSingleton π).comap b).comap g).comap (pullback.snd ρ g) =
        ((idealSheafSpanSingleton π).comap (ρ ≫ b)).comap (pullback.fst ρ g) := by
      rw [comap_comap_eq_of_comp_eq pullback.condition.symm, Scheme.IdealSheafData.comap_comp]
    have e2 : comapFamily (comapFamily dd g) (pullback.snd ρ g) = comapFamily (comapFamily dd ρ) (pullback.fst ρ g) :=
      funext fun j => comap_comap_eq_of_comp_eq pullback.condition.symm _
    rw [e1, e2, isSncAt_comap_iff H hq hS w hw2, Scheme.IdealSheafData.comap_comp]
    refine h4 _ ?_
    rw [← SetLike.mem_coe, support_comap_idealSheafSpanSingleton]
    simpa using hm

include H hsq hS hI in
theorem hasLogResolution_of_comap [LocallyOfFiniteType b] {ι : Type} (dd : ι → S'.IdealSheafData)
    (h : HasLogResolution X (((idealSheafSpanSingleton π).comap b).comap g) (comapFamily dd g)) : HasLogResolution S' ((idealSheafSpanSingleton π).comap b) dd := by
  obtain ⟨a, W, ρ, h1, h2, h3, h4⟩ := h
  have := H.flat
  have := isAffineHom hsq
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) hsq.flip inferInstance
  have : IsLocallyNoetherian S' := LocallyOfFiniteType.isLocallyNoetherian b
  have : LocallyOfFiniteType b' := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hsq inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian b'
  have hE := support_comap_comap_idealSheafSpanSingleton (π := π) hsq
  have hd : (a.map g).comap g = a := idealSheaf_descends_of_support_subset_zeroLocus H hsq a fun x hx => by rw [← hE]; exact h2 hx
  obtain ⟨W₀, ρ₀, h₀⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf S' (a.map g)
  have : LocallyOfFiniteType ρ₀ := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf h₀
  have hb2 : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd ρ₀ g) a := hd ▸ BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat h₀ g
  obtain ⟨e, he, hec⟩ := LocalResolutionPropertyOfCompletion.exists_isIso_comp_eq_of_isBlowupAlongIdealSheaf h1 hb2
  have hW : IsPullback (e ≫ pullback.fst ρ₀ g) ρ ρ₀ g :=
    IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, hec]⟩ (asIso e) rfl hec
  have hq : IsPullback (e ≫ pullback.fst ρ₀ g) (ρ ≫ b') (ρ₀ ≫ b) (Spec.map (CommRingCat.ofHom φ)) := hW.paste_vert hsq
  have hsupp : ∀ y ∈ ((a.map g).support : Set S'), b.base y ∈ zeroLocus π := by
    intro y hy
    rw [Scheme.IdealSheafData.support_map] at hy
    refine closure_minimal ?_ ((isClosed_zeroLocus π).preimage b.continuous) hy
    rintro _ ⟨x, hx, rfl⟩
    have : x ∈ g.base ⁻¹' (b.base ⁻¹' zeroLocus π) := by rw [preimage_preimage_zeroLocus_eq hsq, ← hE]; exact h2 hx
    exact this
  refine ⟨a.map g, W₀, ρ₀, h₀, fun y hy => ?_, fun y hy => ?_, fun w hw => ?_⟩
  · rw [support_comap_idealSheafSpanSingleton]; exact hsupp y hy
  · by_cases hv : b.base y ∈ zeroLocus π
    · obtain ⟨x, rfl⟩ := exists_base_eq_of_mem_zeroLocus H hsq y hv
      have hx : b'.base x ∈ zeroLocus (φ π) := by
        have : x ∈ g.base ⁻¹' (b.base ⁻¹' zeroLocus π) := hv
        rwa [preimage_preimage_zeroLocus_eq hsq] at this
      refine (isInvertibleAt_comap_iff hI g (a.map g) x).1 ?_
      rw [hd]
      exact h3 x ((isSncAt_comap_iff H hsq hS x hx dd).2 hy)
    · exact isInvertibleAt_of_not_mem_support _ _ fun hy' => hv (hsupp y hy')
  · have hwv : (ρ₀ ≫ b).base w ∈ zeroLocus π := by
      rw [← SetLike.mem_coe, support_comap_idealSheafSpanSingleton] at hw; simpa using hw
    obtain ⟨t, rfl⟩ := exists_base_eq_of_mem_zeroLocus H hq w hwv
    have ht : (ρ ≫ b').base t ∈ zeroLocus (φ π) := by
      have : t ∈ (e ≫ pullback.fst ρ₀ g).base ⁻¹' ((ρ₀ ≫ b).base ⁻¹' zeroLocus π) := hwv
      rwa [preimage_preimage_zeroLocus_eq hq] at this
    have h5 := h4 t (by rw [← SetLike.mem_coe, hE]; simpa using ht)
    have e1 : (((idealSheafSpanSingleton π).comap b).comap g).comap ρ = ((idealSheafSpanSingleton π).comap (ρ₀ ≫ b)).comap (e ≫ pullback.fst ρ₀ g) := by
      rw [comap_comap_eq_of_comp_eq hW.w.symm, ← Scheme.IdealSheafData.comap_comp (idealSheafSpanSingleton π) ρ₀ b]
    have e2 : comapFamily (comapFamily dd g) ρ = comapFamily (comapFamily dd ρ₀) (e ≫ pullback.fst ρ₀ g) := funext fun j => comap_comap_eq_of_comp_eq hW.w.symm _
    rw [e1, e2, isSncAt_comap_iff H hq hS t ht] at h5
    rw [← Scheme.IdealSheafData.comap_comp]
    exact h5

include H hS hI in
theorem specHasLogResolutionAfterBlowup_iff_map {ι : Type} (hh : ι → A) : SpecHasLogResolutionAfterBlowup A π hh ↔ SpecHasLogResolutionAfterBlowup C (φ π) (fun j => φ (hh j)) := by
  have := H.flat
  set c := Spec.map (CommRingCat.ofHom φ) with hc
  constructor
  · intro h S' b' J' hb hJ
    have hid : IsPullback c (𝟙 _) (𝟙 _) c := IsPullback.of_vert_isIso ⟨by simp⟩
    have hd : (J'.map c).comap c = J' := idealSheaf_descends_of_support_subset_zeroLocus H hid J' (by rw [hJ]; simp)
    have hs : ((J'.map c).support : Set _) = zeroLocus π := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rw [Scheme.IdealSheafData.support_map]
        refine closure_minimal ?_ (isClosed_zeroLocus π)
        rintro _ ⟨x, hx, rfl⟩
        have : x ∈ zeroLocus (φ π) := hJ ▸ hx
        exact this
      · obtain ⟨x, rfl⟩ := H.onto y hy
        have : x ∈ (((J'.map c).comap c).support : Set _) := by rw [hd, hJ]; exact hy
        rwa [support_comap] at this
    obtain ⟨S₀, b₀, h₀⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf _ (J'.map c)
    have : LocallyOfFiniteType b₀ := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf h₀
    have hb2 : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd b₀ c) J' := hd ▸ BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat h₀ c
    obtain ⟨e, he, hec⟩ := LocalResolutionPropertyOfCompletion.exists_isIso_comp_eq_of_isBlowupAlongIdealSheaf hb hb2
    have hP : IsPullback (e ≫ pullback.fst b₀ c) b' b₀ c :=
      IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, hec]⟩ (asIso e) rfl hec
    have hu := hasLogResolution_comap H hP hS hI _ (h S₀ b₀ _ h₀ hs)
    beta_reduce
    rw [idealSheafSpanSingleton_map_comap_eq_comap_comap hP, comapFamily_idealSheafSpanSingleton_map hP]
    exact hu
  · intro h S' b J hb hJ
    have : LocallyOfFiniteType b := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
    have hP := IsPullback.of_hasPullback b c
    have h1 := h _ (pullback.snd b c) _ (BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat hb c) (by rw [support_comap, hJ]; rfl)
    beta_reduce at h1
    rw [idealSheafSpanSingleton_map_comap_eq_comap_comap hP, comapFamily_idealSheafSpanSingleton_map hP] at h1
    exact hasLogResolution_of_comap H hP hS hI _ h1

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.LogResolutionCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem specHasLogResolutionIffAdicCompletion (hD : IsSncIdealFamilyMapIffOfFlat.{u}) (hI : IsInvertibleIdealMapIffOfFlat.{u}) : SpecHasLogResolutionIffAdicCompletion.{u} := by
  intro R _ _ π ι h
  have := Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution.isNoetherianRing_adicCompletion R (Ideal.span {π})
  exact LogResolutionCompletion.specHasLogResolutionAfterBlowup_iff_map (Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution.isFlatAdicDenseCoverOfZeroLocus_adicCompletion R π) hD hI h

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
