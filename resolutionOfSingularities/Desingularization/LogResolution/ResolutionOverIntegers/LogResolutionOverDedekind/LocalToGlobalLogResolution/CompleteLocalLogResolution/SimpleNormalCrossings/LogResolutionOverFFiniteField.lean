import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.FiniteTypeLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.TorsionQuotientInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NonRegularLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.StalkIdealOpenImmersion
import Desingularization.LogResolution.FFiniteResolution.ResolutionOverFFiniteField
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.FiniteFieldLogResolution

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem mem_support_comap_iff {X Y : Scheme.{u}} (J : Y.IdealSheafData) (g : X ⟶ Y) (x : X) :
    x ∈ (J.comap g).support ↔ g.base x ∈ J.support := by
  show x ∈ ((J.comap g).support : Set X) ↔ _
  rw [support_comap]; rfl

theorem isInvertibleAt_of_not_mem_support (hBS : MemSupportIffStalkIdealNeTop.{u}) {Y : Scheme.{u}} (a : Y.IdealSheafData) (y : Y) (h : y ∉ a.support) :
    IsInvertibleAt a y := by
  have ht : stalkIdeal a y = ⊤ := by
    by_contra hc
    exact h ((hBS Y a y).2 hc)
  unfold IsInvertibleAt IsInvertibleIdeal
  exact ⟨1, Submonoid.one_mem _, by rw [ht, Ideal.span_singleton_one]⟩

theorem isPrincipal_stalkIdeal_of_isInvertibleAt {Y : Scheme.{u}} {a : Y.IdealSheafData} {y : Y} (h : IsInvertibleAt a y) :
    (stalkIdeal a y).IsPrincipal := by
  unfold IsInvertibleAt IsInvertibleIdeal at h
  obtain ⟨f, -, hf⟩ := h
  exact ⟨⟨f, hf⟩⟩

theorem isPrincipal_stalkIdeal_comap {X Y : Scheme.{u}} (g : X ⟶ Y) (I : Y.IdealSheafData) (x : X)
    (h : (stalkIdeal I (g.base x)).IsPrincipal) : (stalkIdeal (I.comap g) x).IsPrincipal := by
  obtain ⟨⟨f, hf⟩⟩ := h
  refine ⟨⟨(g.stalkMap x).hom f, ?_⟩⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkVanishingIdeal.stalkIdeal_comap, hf]
  show Ideal.map _ (Ideal.span {f}) = Ideal.span {_}
  rw [Ideal.map_span, Set.image_singleton]

theorem isRegularLocalRing_of_isSncAt {Y : Scheme.{u}} {E : Y.IdealSheafData} {ι : Type} {dd : ι → Y.IdealSheafData} {y : Y}
    (h : IsSncAt E dd y) : IsRegularLocalRing (Y.presheaf.stalk y) := by
  unfold IsSncAt IsSncIdealFamily at h
  exact h.1

theorem isSncAt_comap_of_not_mem_support (hGI : IsSncAtIffOfIsIsoStalkMap.{u}) {W Y : Scheme.{u}} {ρ : W ⟶ Y} {K : Y.IdealSheafData}
    (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ K) (E : Y.IdealSheafData) (hK : (K.support : Set Y) ⊆ E.support) {ι : Type}
    (dd : ι → Y.IdealSheafData) (w : W) (hw : ρ.base w ∉ E.support) (hg : IsSncAt E dd (ρ.base w)) :
    IsSncAt (E.comap ρ) (comapFamily dd ρ) w := by
  have hi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isIso_stalkMap_off_center hb w (fun h => hw (hK h))
  exact ((hGI W Y ρ w hi).1 E ι dd).2 hg

theorem isSncAt_comap_iff_isSimpleNormalCrossingsAt_preimage (hCl : IsSncAtIffIsSimpleNormalCrossingsAt.{u}) (hIE : IsInvertibleAtIffIsEffectiveCartier.{u}) (hGI : IsSncAtIffOfIsIsoStalkMap.{u}) {Y V : Scheme.{u}} [IsLocallyNoetherian V]
    (E : Y.IdealSheafData) (hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E) {ι : Type} [Finite ι] (dd : ι → Y.IdealSheafData)
    (hdd : ∀ j y, (stalkIdeal (dd j) y).IsPrincipal) (hgood : ∀ y, y ∉ E.support → IsSncAt E dd y)
    {ρ : V ⟶ Y} {K : Y.IdealSheafData} (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ K) (hK : (K.support : Set Y) ⊆ E.support) (v : V)
    (hsep : ∀ j, IsLocallyIrreducibleAt V (ρ.base ⁻¹' E.support) (ρ.base ⁻¹' (dd j).support) v) :
    (IsSncAt (E.comap ρ) (comapFamily dd ρ) v ↔
      IsSimpleNormalCrossingsAt V (ρ.base ⁻¹' ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y))) v) := by
  have hEC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hb hE
  have key := hCl V (E.comap ρ) ι (comapFamily dd ρ) v (isPrincipal_stalkIdeal_of_isInvertibleAt ((hIE V _).2 hEC v))
    (fun j => isPrincipal_stalkIdeal_comap ρ (dd j) v (hdd j _))
    (fun t _ ht => isSncAt_comap_of_not_mem_support hGI hb E hK dd t (fun h => ht ((mem_support_comap_iff E ρ t).2 h))
      (hgood _ (fun h => ht ((mem_support_comap_iff E ρ t).2 h))))
    (fun j => by simpa only [comapFamily, support_comap] using hsep j)
  simpa only [comapFamily, support_comap, Set.preimage_union, Set.preimage_iUnion] using key

theorem interior_preimage_support_eq_empty (hExistsGeneralization : ExistsGeneralizationOfPrimeStalk.{u}) (hBL : StalkIsLocalizationOfGeneralization.{u}) (hBI : StalkIdealGeneralizationEqMap.{u}) (hBS : MemSupportIffStalkIdealNeTop.{u}) (hIE : IsInvertibleAtIffIsEffectiveCartier.{u})
    (hGI : IsSncAtIffOfIsIsoStalkMap.{u}) {Y V : Scheme.{u}} [IsLocallyNoetherian V] (E : Y.IdealSheafData)
    (hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E) {ι : Type} (dd : ι → Y.IdealSheafData) (hgood : ∀ y, y ∉ E.support → IsSncAt E dd y)
    {ρ : V ⟶ Y} {K : Y.IdealSheafData} (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ K) (hK : (K.support : Set Y) ⊆ E.support)
    (hreg : ∀ v : V, IsRegularLocalRing (V.presheaf.stalk v)) :
    interior (ρ.base ⁻¹' ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y))) = ∅ := by
  have hEC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hb hE
  refine Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_
  have := hreg t
  obtain ⟨t', h, hq⟩ := hExistsGeneralization V t ⊥
  have hbot : ∀ a, (V.presheaf.stalkSpecializes h).hom a ∈ maximalIdeal (V.presheaf.stalk t') → a = 0 := by
    intro a ha
    have : a ∈ (⊥ : Ideal (V.presheaf.stalk t)) := by rw [hq]; exact ha
    exact (Ideal.mem_bot).1 this
  have hE' : t' ∉ (E.comap ρ).support := by
    intro hm
    have hI := (hIE V _).2 hEC t
    unfold IsInvertibleAt IsInvertibleIdeal at hI
    obtain ⟨g, hg, hgI⟩ := hI
    apply (hBS V _ t').1 hm
    rw [hBI V _ t' t h, hgI, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    by_contra hu
    exact nonZeroDivisors.ne_zero hg (hbot g ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu)))
  have hfield : maximalIdeal (V.presheaf.stalk t') = ⊥ := by
    have hL := hBL V t' t h
    let _ := (V.presheaf.stalkSpecializes h).hom.toAlgebra
    have : IsLocalization.AtPrime (V.presheaf.stalk t')
        ((maximalIdeal (V.presheaf.stalk t')).comap (V.presheaf.stalkSpecializes h).hom) := hL
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective
      ((maximalIdeal (V.presheaf.stalk t')).comap (V.presheaf.stalkSpecializes h).hom).primeCompl x
    have h1 := IsLocalization.mk'_spec (V.presheaf.stalk t') a s
    have h2 := Ideal.mul_mem_right (algebraMap _ (V.presheaf.stalk t') (s : V.presheaf.stalk t)) _ hx
    rw [h1] at h2
    have ha : a = 0 := hbot a h2
    subst ha
    show IsLocalization.mk' (V.presheaf.stalk t') (0 : V.presheaf.stalk t) s ∈ ⊥
    rw [IsLocalization.mk'_zero]
    exact Submodule.zero_mem _
  have hdim : ringKrullDim (V.presheaf.stalk t') = 0 :=
    ringKrullDim_eq_zero_of_isField ((isField_iff_maximalIdeal_eq).2 hfield)
  have hρE : ρ.base t' ∉ E.support := fun hm => hE' ((mem_support_comap_iff E ρ t').2 hm)
  have hG := isSncAt_comap_of_not_mem_support hGI hb E hK dd t' hρE (hgood _ hρE)
  unfold IsSncAt IsSncIdealFamily at hG
  obtain ⟨-, n, z, b, a, ⟨-, hn⟩, -, hH, -⟩ := hG
  rw [hdim] at hn
  have hn0 : n = 0 := by exact_mod_cast hn
  subst hn0
  have hdd : ∀ j, t' ∉ ((dd j).comap ρ).support := by
    intro j hm
    apply (hBS V _ t').1 hm
    have := hH j
    simp only [comapFamily, Finset.univ_eq_empty, Finset.prod_empty, Ideal.span_singleton_one] at this
    exact this
  have ht' : t' ∈ interior (ρ.base ⁻¹' ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y))) :=
    h.mem_open isOpen_interior ht
  rcases interior_subset ht' with hm | hm
  · exact hρE hm
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hm
    exact hdd j ((mem_support_comap_iff (dd j) ρ t').2 hj)

theorem hasLogResolutionOverFFiniteField (hSep : ExistsBlowupIsLocallyIrreducibleAt.{u}) (hKeep : IsLocallyIrreducibleAtOfBlowup.{u}) (hGS : IsLocallyIrreducibleAtOfIsSncAt.{u}) (hCl : IsSncAtIffIsSimpleNormalCrossingsAt.{u}) (hLR : ExistsLogResolutionOfRegular.{u})
    (hIC : IsInvertibleAtBlowupComp.{u}) (hGI : IsSncAtIffOfIsIsoStalkMap.{u}) (hIE : IsInvertibleAtIffIsEffectiveCartier.{u}) (hExistsGeneralization : ExistsGeneralizationOfPrimeStalk.{u}) (hBL : StalkIsLocalizationOfGeneralization.{u}) (hBI : StalkIdealGeneralizationEqMap.{u})
    (hBS : MemSupportIffStalkIdealNeTop.{u}) : HasLogResolutionOverFFiniteField.{u} := by
  intro k _ p _ _ hk Y f _ _ _ E hE ι _ dd hdd hgood
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian Y := {}
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨a1, W1, ρ1, hb1, hs1, hinv1, hsep1⟩ := hSep Y (E.support : Set Y) E.support.isClosed c
    (fun i => (dd (e.symm i)).support) (fun i y hy => hGS Y E ι dd y (hgood y hy) _)
  have hsepW1 : ∀ j (w : W1), IsLocallyIrreducibleAt W1 (ρ1.base ⁻¹' E.support) (ρ1.base ⁻¹' (dd j).support) w := by
    intro j w
    have := hsep1 (e j) w
    rwa [Equiv.symm_apply_apply] at this
  have : IsProper ρ1 := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb1
  have : IsLocallyNoetherian W1 := LocallyOfFiniteType.isLocallyNoetherian (ρ1 ≫ f)
  have : CompactSpace W1 := QuasiCompact.compactSpace_of_compactSpace (ρ1 ≫ f)
  have : IsNoetherian W1 := {}
  have hreg1 : ∀ w : W1, ρ1.base w ∉ E.support → IsRegularLocalRing (W1.presheaf.stalk w) :=
    fun w hw => isRegularLocalRing_of_isSncAt (isSncAt_comap_of_not_mem_support hGI hb1 E hs1 dd w hw (hgood _ hw))
  have : IsReduced W1 := isReduced_of_isRegularLocalRing_stalk_off_support (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hb1 hE)
    (fun w hw => hreg1 w (fun h => hw ((mem_support_comap_iff E ρ1 w).2 h)))
  obtain ⟨a2, W2, ρ2, -, hb2, hs2, hreg2, -⟩ :=
    Desingularization.LogResolution.FFiniteRings.ResolutionByOneBlowup.reducedResolutionByOneBlowupOverFFiniteField k p hk W1 (ρ1 ≫ f)
  have hs2' : (a2.support : Set W1) ⊆ ρ1.base ⁻¹' E.support := fun w hw => by
    by_contra hc
    exact hs2 hw (hreg1 w hc)
  obtain ⟨K21, hb21, hs21⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup Y W1 W2 ρ1 ρ2 a1 a2 hb1 hb2
  have hK21 : (K21.support : Set Y) ⊆ E.support := by
    intro y hy
    rcases hs21 hy with h | ⟨w, hw, rfl⟩
    · exact hs1 h
    · exact hs2' hw
  have : IsProper ρ2 := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb2
  have : IsLocallyNoetherian W2 := LocallyOfFiniteType.isLocallyNoetherian ((ρ2 ≫ ρ1) ≫ f)
  have hsep2 : ∀ j (w : W2), IsLocallyIrreducibleAt W2 ((ρ2 ≫ ρ1).base ⁻¹' E.support) ((ρ2 ≫ ρ1).base ⁻¹' (dd j).support) w :=
    fun j w => hKeep W1 W2 ρ2 a2 hb2 _ _ hs2' w (hsepW1 j _)
  have hB0 : IsClosed ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y)) :=
    E.support.isClosed.union (isClosed_iUnion_of_finite fun j => (dd j).support.isClosed)
  obtain ⟨a3, W3, ρ3, hb3, hs3, hinv3, hsnc3⟩ := hLR k p hk W2 ((ρ2 ≫ ρ1) ≫ f) hreg2
    ((ρ2 ≫ ρ1).base ⁻¹' ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y))) ((ρ2 ≫ ρ1).base ⁻¹' E.support)
    (hB0.preimage (ρ2 ≫ ρ1).continuous) (E.support.isClosed.preimage (ρ2 ≫ ρ1).continuous)
    (Set.preimage_mono Set.subset_union_left)
    (interior_preimage_support_eq_empty hExistsGeneralization hBL hBI hBS hIE hGI E hE dd hgood hb21 hK21 hreg2)
    (fun x hx => (isSncAt_comap_iff_isSimpleNormalCrossingsAt_preimage hCl hIE hGI E hE dd hdd hgood hb21 hK21 x (fun j => hsep2 j x)).1
      (isSncAt_comap_of_not_mem_support hGI hb21 E hK21 dd x hx (hgood _ hx)))
  have : IsProper ρ3 := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb3
  have : IsLocallyNoetherian W3 := LocallyOfFiniteType.isLocallyNoetherian (ρ3 ≫ (ρ2 ≫ ρ1) ≫ f)
  obtain ⟨K32, hb32, hs32⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup W1 W2 W3 ρ2 ρ3 a2 a3 hb2 hb3
  have hK32 : (K32.support : Set W1) ⊆ ρ1.base ⁻¹' E.support := by
    intro w hw
    rcases hs32 hw with h | ⟨w2, hw2, rfl⟩
    · exact hs2' h
    · exact hs3 hw2
  obtain ⟨K, hbK, hsK⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup Y W1 W3 ρ1 (ρ3 ≫ ρ2) a1 K32 hb1 hb32
  have hK : (K.support : Set Y) ⊆ E.support := by
    intro y hy
    rcases hsK hy with h | ⟨w, hw, rfl⟩
    · exact hs1 h
    · exact hK32 hw
  refine ⟨K, W3, (ρ3 ≫ ρ2) ≫ ρ1, hbK, hK, ?_, ?_⟩
  · intro y hy
    have hy1 : y ∉ a1.support := hinv1 y (fun i => hGS Y E ι dd y hy _)
    refine hIC Y W1 W3 ρ1 (ρ3 ≫ ρ2) a1 K K32 hb1 hb32 hbK y (isInvertibleAt_of_not_mem_support hBS _ _ hy1) ?_
    rintro w rfl
    have i1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isIso_stalkMap_off_center hb1 w hy1
    have hwreg : IsRegularLocalRing (W1.presheaf.stalk w) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isRegularLocalRing_of_isIso ρ1 w (isRegularLocalRing_of_isSncAt hy)
    have hw2 : w ∉ a2.support := fun h => hs2 h hwreg
    refine hIC W1 W2 W3 ρ2 ρ3 a2 K32 a3 hb2 hb3 hb32 w (isInvertibleAt_of_not_mem_support hBS _ _ hw2) ?_
    rintro w2 rfl
    apply hinv3 w2
    have i2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution.isIso_stalkMap_off_center hb2 w2 hw2
    have i21 : IsIso ((ρ2 ≫ ρ1).stalkMap w2) := by
      rw [Scheme.Hom.stalkMap_comp]; exact IsIso.comp_isIso' i1 i2
    exact (isSncAt_comap_iff_isSimpleNormalCrossingsAt_preimage hCl hIE hGI E hE dd hdd hgood hb21 hK21 w2 (fun j => hsep2 j w2)).1
      (((hGI W2 Y (ρ2 ≫ ρ1) w2 i21).1 E ι dd).2 hy)
  · intro w _
    have hsep3 : ∀ j, IsLocallyIrreducibleAt W3 (((ρ3 ≫ ρ2) ≫ ρ1).base ⁻¹' E.support)
        (((ρ3 ≫ ρ2) ≫ ρ1).base ⁻¹' (dd j).support) w :=
      fun j => hKeep W2 W3 ρ3 a3 hb3 _ _ hs3 w (hsep2 j _)
    exact (isSncAt_comap_iff_isSimpleNormalCrossingsAt_preimage hCl hIE hGI E hE dd hdd hgood hbK hK w hsep3).2 (hsnc3 w)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.FiniteFieldLogResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem hasLogResolutionOverFFiniteField (hSep : ExistsBlowupIsLocallyIrreducibleAt.{u}) (hKeep : IsLocallyIrreducibleAtOfBlowup.{u}) (hGS : IsLocallyIrreducibleAtOfIsSncAt.{u}) (hCl : IsSncAtIffIsSimpleNormalCrossingsAt.{u}) (hLR : ExistsLogResolutionOfRegular.{u})
    (hIC : IsInvertibleAtBlowupComp.{u}) (hGI : IsSncAtIffOfIsIsoStalkMap.{u}) (hIE : IsInvertibleAtIffIsEffectiveCartier.{u}) (hExistsGeneralization : ExistsGeneralizationOfPrimeStalk.{u}) (hBL : StalkIsLocalizationOfGeneralization.{u}) (hBI : StalkIdealGeneralizationEqMap.{u})
    (hBS : MemSupportIffStalkIdealNeTop.{u}) : HasLogResolutionOverFFiniteField.{u} :=
  Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.FiniteFieldLogResolution.hasLogResolutionOverFFiniteField hSep hKeep hGS hCl hLR hIC hGI hIE hExistsGeneralization hBL hBI hBS

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
