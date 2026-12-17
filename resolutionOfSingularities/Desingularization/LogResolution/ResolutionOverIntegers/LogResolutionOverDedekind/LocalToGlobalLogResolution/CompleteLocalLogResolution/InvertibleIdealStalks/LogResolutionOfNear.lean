import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.GoodPullbackGluing

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem quasiCompact_of_isOpenImmersion {U Y : Scheme.{u}} [IsNoetherian Y] (j : U ⟶ Y) [IsOpenImmersion j] : QuasiCompact j := by
  haveI : NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  infer_instance

theorem isNoetherian_of_isBlowupAlongIdealSheaf {X X' : Scheme.{u}} [IsNoetherian X] {π : X' ⟶ X} {J : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) :
    IsNoetherian X' := by
  have := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf h
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

theorem isIso_stalkMap_of_isInvertibleAt (h1 : IsIsoRestrictOfIsInvertibleAt.{u}) (hs : IsInvertibleAtNhds.{u}) {X X' : Scheme.{u}} [IsLocallyNoetherian X] {π : X' ⟶ X}
    {J : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J) (w : X') (hw : IsInvertibleAt J (π w)) : IsIso (π.stalkMap w) := by
  obtain ⟨V, hyV, hV⟩ := hs X J (π w) hw
  have : IsIso (π ∣_ V) := h1 X X' π J h V hV
  have e := morphismRestrictStalkMap π V ⟨w, hyV⟩
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).mp
    (((isIso_iff_isIso_stalkMap (π ∣_ V)).mp this).2 _)

theorem comapFamily_comapFamily {X Y Z : Scheme.{u}} {ι : Type} (dd : ι → Z.IdealSheafData) (f : X ⟶ Y) (g : Y ⟶ Z) :
    comapFamily (comapFamily dd g) f = comapFamily dd (f ≫ g) := by
  funext j; simp only [comapFamily, Scheme.IdealSheafData.comap_comp]

def IsGoodPullback {Y W : Scheme.{u}} (E : Y.IdealSheafData) {ι : Type} (dd : ι → Y.IdealSheafData) (ρ : W ⟶ Y) (w : W) : Prop :=
  IsSncAt (E.comap ρ) (comapFamily dd ρ) w

theorem isGoodPullback_comp_iff (hI : IsSncAtIffOfIsIsoStalkMap.{u}) {X W Y : Scheme.{u}} (E : Y.IdealSheafData) {ι : Type} (dd : ι → Y.IdealSheafData)
    (f : X ⟶ W) (ρ : W ⟶ Y) (x : X) [IsIso (f.stalkMap x)] : IsGoodPullback E dd (f ≫ ρ) x ↔ IsGoodPullback E dd ρ (f x) := by
  unfold IsGoodPullback
  rw [Scheme.IdealSheafData.comap_comp, ← comapFamily_comapFamily]
  exact (hI X W f x inferInstance).1 _ _ _

theorem isGoodPullback_iff_isSncAt (hI : IsSncAtIffOfIsIsoStalkMap.{u}) {W Y : Scheme.{u}} (E : Y.IdealSheafData) {ι : Type} (dd : ι → Y.IdealSheafData)
    (ρ : W ⟶ Y) (w : W) [IsIso (ρ.stalkMap w)] : IsGoodPullback E dd ρ w ↔ IsSncAt E dd (ρ w) :=
  (hI W Y ρ w inferInstance).1 _ _ _

def ExistsBlowupGoodOver (Y : Scheme.{u}) (E : Y.IdealSheafData) {ι : Type} (dd : ι → Y.IdealSheafData) (U : Y.Opens) : Prop :=
  ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ Y), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set Y) ⊆ E.support ∧
    (∀ y, IsSncAt E dd y → IsInvertibleAt a y) ∧ ∀ w : W, ρ w ∈ E.support → ρ w ∈ U → IsGoodPullback E dd ρ w

theorem stalkIdeal_top {X : Scheme.{u}} (x : X) : stalkIdeal (⊤ : X.IdealSheafData) x = ⊤ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  apply eq_top_iff.mpr
  refine le_trans ?_ (le_iSup₂ (f := fun (U : X.affineOpens) (hx : x ∈ U.1) =>
    Ideal.map (X.presheaf.germ U.1 x hx).hom ((⊤ : X.IdealSheafData).ideal U)) ⟨U, hU⟩ hxU)
  simp [Ideal.map_top]

theorem isInvertibleAt_top {X : Scheme.{u}} (x : X) : IsInvertibleAt (⊤ : X.IdealSheafData) x :=
  ⟨1, one_mem _, by rw [stalkIdeal_top, Ideal.span_singleton_one]⟩

theorem existsBlowupGoodOver_sup_opensRange (hC : IsInvertibleAtMapOfOpenImmersion.{u}) (hG : IsSncAtOfSpecializes.{u}) (hI : IsSncAtIffOfIsIsoStalkMap.{u}) (hK : IsInvertibleAtBlowupComp.{u}) (h1 : IsIsoRestrictOfIsInvertibleAt.{u})
    (hs : IsInvertibleAtNhds.{u}) (Y : Scheme.{u}) [IsNoetherian Y] (E : Y.IdealSheafData) {ι : Type}
    (dd : ι → Y.IdealSheafData) (U : Y.Opens) (hU : ExistsBlowupGoodOver Y E dd U) (V : Scheme.{u}) (j : V ⟶ Y) [IsOpenImmersion j]
    (hloc : HasLogResolutionAfterBlowup V (E.comap j) (comapFamily dd j)) : ExistsBlowupGoodOver Y E dd (U ⊔ j.opensRange) := by
  classical
  obtain ⟨a, W, ρ, ha, hsupp, hinv, hgood⟩ := hU
  haveI : IsNoetherian W := isNoetherian_of_isBlowupAlongIdealSheaf ha
  set h := pullback.fst ρ j with hh
  set b := pullback.snd ρ j with hb'
  have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b (a.comap j) := Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_comap_of_flat ha j
  have hcond : h ≫ ρ = b ≫ j := pullback.condition
  have hsupp' : ((a.comap j).support : Set V) ⊆ (E.comap j).support := by
    intro x hx
    rw [Scheme.IdealSheafData.support_comap] at hx ⊢
    exact hsupp hx
  obtain ⟨aS, S'', πS, hπS, hSsupp, hSinv, hSgood⟩ := hloc (pullback ρ j) b (a.comap j) hb hsupp'
  have hEq : ∀ p, IsSncAt ((E.comap j).comap b) (comapFamily (comapFamily dd j) b) p ↔ IsGoodPullback E dd ρ (h p) := by
    intro p
    rw [← isGoodPullback_comp_iff hI E dd h ρ p, hcond]
    unfold IsGoodPullback
    rw [Scheme.IdealSheafData.comap_comp, ← comapFamily_comapFamily]
  haveI : QuasiCompact h := quasiCompact_of_isOpenImmersion h
  set J' := aS.map h with hJ'
  have C1 : ∀ w : W, IsGoodPullback E dd ρ w → IsInvertibleAt J' w := by
    intro w hw
    refine hC (pullback ρ j) W h aS w hw.1 (fun p hp => hSinv p ((hEq p).mpr ?_))
    exact hG W (E.comap ρ) ι (comapFamily dd ρ) (h p) w hp hw
  have C2 : ∀ w : W, IsSncAt E dd (ρ w) → IsGoodPullback E dd ρ w := by
    intro w hw
    haveI := isIso_stalkMap_of_isInvertibleAt h1 hs ha w (hinv _ hw)
    exact (isGoodPullback_iff_isSncAt hI E dd ρ w).mpr hw
  obtain ⟨W'', π', hπ'⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf W J'
  obtain ⟨K, hKb, hKsupp⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup Y W W'' ρ π' a J' ha hπ'
  refine ⟨K, W'', π' ≫ ρ, hKb, ?_, ?_, ?_⟩
  · intro t ht
    rcases hKsupp ht with h0 | ⟨w, hw, rfl⟩
    · exact hsupp h0
    · have hcl : (J'.support : Set W) ⊆ ρ.base ⁻¹' (E.support : Set Y) := by
        rw [hJ', Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
        refine closure_minimal ?_ (E.support.isClosed.preimage ρ.continuous)
        rintro _ ⟨p, hp, rfl⟩
        have hp' := hSsupp hp
        rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at hp'
        show ρ (h p) ∈ E.support
        rw [← Scheme.Hom.comp_apply, hcond, Scheme.Hom.comp_apply]
        exact hp'
      exact hcl hw
  · intro y hy
    refine hK Y W W'' ρ π' a K J' ha hπ' hKb y (hinv y hy) ?_
    rintro w rfl
    exact C1 w (C2 w hy)
  · intro w'' hE hU'
    have hE' : ρ (π' w'') ∈ E.support := by rwa [Scheme.Hom.comp_apply] at hE
    rcases (Opens.mem_sup.mp hU') with hA | hB
    · have hw : IsGoodPullback E dd ρ (π' w'') := hgood _ hE' (by rwa [Scheme.Hom.comp_apply] at hA)
      haveI := isIso_stalkMap_of_isInvertibleAt h1 hs hπ' w'' (C1 _ hw)
      exact (isGoodPullback_comp_iff hI E dd π' ρ w'').mpr hw
    · have hBr : ρ (π' w'') ∈ Set.range j.base := by rw [← Scheme.Hom.comp_apply]; exact hB
      have hw1 : π' w'' ∈ Set.range h.base := by rw [hh, Scheme.Pullback.range_fst]; exact hBr
      have hw2 : w'' ∈ Set.range (pullback.fst π' h).base := by rw [Scheme.Pullback.range_fst]; exact hw1
      obtain ⟨q, rfl⟩ := hw2
      have hbP : Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd π' h) aS := Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.isBlowupAlongIdealSheaf_pullback_snd_of_map h aS hπ'
      obtain ⟨e, he⟩ := hbP.exists_iso hπS
      rw [← isGoodPullback_comp_iff hI E dd (pullback.fst π' h) (π' ≫ ρ) q]
      have hc2 : pullback.fst π' h ≫ π' ≫ ρ = e.hom ≫ πS ≫ b ≫ j := by
        rw [← Category.assoc, pullback.condition, Category.assoc, hcond, ← he, Category.assoc]
      rw [hc2, isGoodPullback_comp_iff hI E dd e.hom (πS ≫ b ≫ j) q]
      have hmem : πS (e.hom q) ∈ ((E.comap j).comap b).support := by
        rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
        show j (b (πS (e.hom q))) ∈ E.support
        have hx : (e.hom ≫ πS ≫ b ≫ j) q = (pullback.fst π' h ≫ π' ≫ ρ) q := by rw [hc2]
        simp only [Scheme.Hom.comp_apply] at hx
        rw [hx]; exact hE'
      have hgS := hSgood (e.hom q) hmem
      unfold IsGoodPullback
      rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← comapFamily_comapFamily, ← comapFamily_comapFamily]
      exact hgS

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.GoodPullbackGluing

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.GoodPullbackGluing

theorem hasLogResolution_of_near (hC : IsInvertibleAtMapOfOpenImmersion.{u}) (hG : IsSncAtOfSpecializes.{u}) (hI : IsSncAtIffOfIsIsoStalkMap.{u}) (hK : IsInvertibleAtBlowupComp.{u}) (h1 : IsIsoRestrictOfIsInvertibleAt.{u})
    (hs : IsInvertibleAtNhds.{u}) : HasLogResolutionOfNear.{u} := by
  intro Y _ E ι dd hgood
  have h0 : ExistsBlowupGoodOver Y E dd ⊥ := by
    refine ⟨⊤, Y, 𝟙 Y, Desingularization.Blowup.isBlowupAlongIdealSheaf_id_top Y, ?_, fun y _ => isInvertibleAt_top y, fun w _ hw => ?_⟩
    · simp [Scheme.IdealSheafData.support_top]
    · simp at hw
  obtain ⟨U, hU, hmax⟩ := (wellFounded_gt (α := Y.Opens)).has_min {U | ExistsBlowupGoodOver Y E dd U} ⟨⊥, h0⟩
  have hcov : ∀ y ∈ E.support, y ∈ U := by
    intro y hy
    by_contra hyU
    obtain ⟨V, j, hj, hyj, hloc⟩ := hgood y hy
    haveI := hj
    have hBlowupGoodOverSup := existsBlowupGoodOver_sup_opensRange hC hG hI hK h1 hs Y E dd U hU V j hloc
    apply hmax _ hBlowupGoodOverSup
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    apply hyU
    have hy' : y ∈ U ⊔ j.opensRange := Opens.mem_sup.mpr (Or.inr hyj)
    rwa [← heq] at hy'
  obtain ⟨a, W, ρ, ha, hsupp, hinv, hg⟩ := hU
  exact ⟨a, W, ρ, ha, hsupp, hinv, fun w hw => hg w hw (hcov _ hw)⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
