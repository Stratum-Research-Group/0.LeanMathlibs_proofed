import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleIdealLocalization
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace InvertibleIdealStalks

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem isInvertibleIdeal_of_map_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] (e : R ≃+* R') (I : Ideal R)
    (h : IsInvertibleIdeal R' (I.map (e : R →+* R'))) : IsInvertibleIdeal R I := by
  obtain ⟨g, hg, hI⟩ := h
  refine ⟨e.symm g, ?_, ?_⟩
  · rw [← MulEquivClass.map_nonZeroDivisors e.symm]
    exact ⟨g, hg, rfl⟩
  · rw [← Ideal.map_of_equiv (I := I) e, hI, Ideal.map_span, Set.image_singleton]
    rfl

variable {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (a : V.IdealSheafData)

theorem mem_map_ideal_iff_app_eq_zero (U : Y.affineOpens) (s : Γ(Y, U.1)) :
    s ∈ (a.map j).ideal U ↔ ((a.subschemeι ≫ j).app U.1).hom s = 0 := by
  change s ∈ (a.subschemeι ≫ j).ker.ideal U ↔ _
  rw [Scheme.Hom.ker_apply]
  exact RingHom.mem_ker

theorem ker_subschemeι_stalkMap (z : a.subscheme) :
    RingHom.ker (a.subschemeι.stalkMap z).hom = stalkIdeal a (a.subschemeι.base z) := by
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show a.subschemeι.base z ∈ (⊤ : V.Opens) from trivial)
  exact (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel.ker_subschemeι_stalkMap_eq_map_germ a z ⟨U, hU⟩ hzU).trans
    (stalkIdeal_eq_map_germ a _ ⟨U, hU⟩ hzU).symm

theorem germ_app_comp_subschemeι (U : Y.Opens) (s : Γ(Y, U)) (z : a.subscheme) (hz : z ∈ (a.subschemeι ≫ j) ⁻¹ᵁ U) :
    (a.subscheme.presheaf.germ _ z hz).hom (((a.subschemeι ≫ j).app U).hom s) =
      (a.subschemeι.stalkMap z).hom ((j.stalkMap (a.subschemeι.base z)).hom ((Y.presheaf.germ U _ hz).hom s)) := by
  have h1 := Scheme.Hom.germ_stalkMap_apply (a.subschemeι ≫ j) U z hz s
  rw [Scheme.Hom.stalkMap_comp] at h1
  exact h1.symm

theorem germ_mem_stalkIdeal_map_of_generalizations [IsLocallyNoetherian Y] (y : Y) (U : Y.affineOpens) (hy : y ∈ U.1) (s : Γ(Y, U.1))
    (h : ∀ (v : V) (hv : j.base v ∈ U.1), j.base v ⤳ y →
      (j.stalkMap v).hom ((Y.presheaf.germ U.1 (j.base v) hv).hom s) ∈ stalkIdeal a v) :
    (Y.presheaf.germ U.1 y hy).hom s ∈ stalkIdeal (a.map j) y := by
  set φ := a.subschemeι ≫ j with hφ
  set P := φ ⁻¹ᵁ U.1 with hP
  set t := (φ.app U.1).hom s with ht
  let B : Set a.subscheme := {z | ∃ hz : z ∈ P, (a.subscheme.presheaf.germ P z hz).hom t ≠ 0}
  have hBP : B ⊆ (P : Set a.subscheme) := fun z hz => hz.1
  have hB : closure B ∩ (P : Set a.subscheme) ⊆ B := by
    rintro z ⟨hzc, hzP⟩
    by_contra hzB
    have h0 : (a.subscheme.presheaf.germ P z hzP).hom t = (a.subscheme.presheaf.germ P z hzP).hom 0 := by
      rw [map_zero]
      by_contra hne
      exact hzB ⟨hzP, hne⟩
    obtain ⟨W, hzW, iU, iV, hWt⟩ := a.subscheme.presheaf.germ_eq z hzP hzP t 0 h0
    obtain ⟨w, hwW, hwP, hne⟩ := mem_closure_iff.1 hzc W W.isOpen hzW
    apply hne
    have e1 := TopCat.Presheaf.germ_res_apply a.subscheme.presheaf iU w hwW t
    have e2 := TopCat.Presheaf.germ_res_apply a.subscheme.presheaf iV w hwW 0
    rw [hWt, e2, map_zero] at e1
    exact e1.symm
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  have hUN : TopologicalSpace.NoetherianSpace U.1 := noetherianSpace_of_isAffineOpen U.1 U.2
  have hemb : Topology.IsEmbedding φ.base := by
    have hc : (φ.base : a.subscheme → Y) = j.base ∘ a.subschemeι.base := rfl
    rw [hc]
    exact j.isOpenEmbedding.isEmbedding.comp (IsClosedImmersion.isClosedEmbedding a.subschemeι).isEmbedding
  have hPN : TopologicalSpace.NoetherianSpace ↥(P : Set a.subscheme) := by
    let i : ↥(P : Set a.subscheme) → ↥U.1 := fun z => ⟨φ.base z.1, z.2⟩
    have hi : Topology.IsInducing ((Subtype.val : U.1 → Y) ∘ i) :=
      hemb.isInducing.comp Topology.IsInducing.subtypeVal
    haveI : TopologicalSpace.NoetherianSpace {x // x ∈ ((U : Y.Opens) : Set Y)} := hUN
    exact ((Topology.IsInducing.subtypeVal).of_comp_iff.1 hi).noetherianSpace
  have hnot : y ∉ closure (φ.base '' B) := by
    intro hyc
    obtain ⟨z, ⟨hzP, hne⟩, hzy⟩ := exists_specializes_of_mem_closure_image φ.continuous P.isOpen hBP hB hyc
    apply hne
    have hm := h (a.subschemeι.base z) hzP hzy
    rw [← ker_subschemeι_stalkMap a z, RingHom.mem_ker] at hm
    rw [ht, germ_app_comp_subschemeι j a U.1 s z hzP]
    exact hm
  obtain ⟨W, hW, hyW, hWsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := U.1 ⊓ ⟨(closure (φ.base '' B))ᶜ, isClosed_closure.isOpen_compl⟩) ⟨hy, hnot⟩
  have hWU : W ≤ U.1 := fun x hx => (hWsub hx).1
  have hs' : (Y.presheaf.map (homOfLE hWU).op).hom s ∈ (a.map j).ideal ⟨W, hW⟩ := by
    rw [mem_map_ideal_iff_app_eq_zero]
    apply TopCat.Presheaf.section_ext a.subscheme.sheaf
    intro z hz
    have hzP : z ∈ P := hWU hz
    have e : (a.subscheme.presheaf.germ _ z hz).hom ((φ.app W).hom ((Y.presheaf.map (homOfLE hWU).op).hom s)) =
        (a.subscheme.presheaf.germ P z hzP).hom t := by
      rw [ht, germ_app_comp_subschemeι j a W _ z hz, germ_app_comp_subschemeι j a U.1 s z hzP]
      congr 2
      exact TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hWU) _ hz s
    change (a.subscheme.presheaf.germ _ z hz).hom ((φ.app W).hom ((Y.presheaf.map (homOfLE hWU).op).hom s)) =
      (a.subscheme.presheaf.germ _ z hz).hom 0
    rw [e, map_zero]
    by_contra hne
    exact (hWsub hz).2 (subset_closure ⟨z, ⟨hzP, hne⟩, rfl⟩)
  have hm := Ideal.mem_map_of_mem (Y.presheaf.germ W y hyW).hom hs'
  rw [← stalkIdeal_eq_map_germ (a.map j) y ⟨W, hW⟩ hyW] at hm
  have e3 := TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hWU) y hyW s
  rw [← e3]
  exact hm

end InvertibleIdealStalks

theorem isInvertibleAtMapOfOpenImmersion (hLoc : StalkIsLocalizationOfGeneralization.{u}) (hId : StalkIdealGeneralizationEqMap.{u}) : IsInvertibleAtMapOfOpenImmersion.{u} := by
  intro V Y _ j _ _ a y hreg hinv
  obtain ⟨hdom, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (Y.presheaf.stalk y)
  have : IsDomain (Y.presheaf.stalk y) := hdom
  have : UniqueFactorizationMonoid (Y.presheaf.stalk y) := hufd
  have hA : ∀ v : V, (stalkIdeal (a.map j) (j.base v)).map (j.stalkMap v).hom = stalkIdeal a v := fun v => by
    rw [← InvertibleIdealStalks.stalkIdeal_comap j (a.map j) v, Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.comap_map_eq_of_flat_of_mono j a]
  let T := {v : V // j.base v ⤳ y}
  let R : T → Type u := fun t => Y.presheaf.stalk (j.base t.1)
  letI alg : ∀ t, Algebra (Y.presheaf.stalk y) (R t) := fun t =>
    (Y.presheaf.stalkSpecializes t.2).hom.toAlgebra
  let p : T → Ideal (Y.presheaf.stalk y) := fun t =>
    (maximalIdeal (R t)).comap (Y.presheaf.stalkSpecializes t.2).hom
  have hp : ∀ t, (p t).IsPrime := fun t => Ideal.comap_isPrime _ _
  have hl : ∀ t, IsLocalization.AtPrime (R t) (p t) := fun t => hLoc Y (j.base t.1) y t.2
  have hB : ∀ t : T, (stalkIdeal (a.map j) y).map (algebraMap _ (R t)) = stalkIdeal (a.map j) (j.base t.1) :=
    fun t => (hId Y (a.map j) (j.base t.1) y t.2).symm
  refine InvertibleIdealStalks.isInvertibleIdeal_of_localization_atPrime (stalkIdeal (a.map j) y) R p ?_ ?_
  · intro f hf
    obtain ⟨U₀, hyU₀, s₀, rfl⟩ := Y.presheaf.exists_germ_eq f
    obtain ⟨U, hU, hyU, hUU₀⟩ := exists_isAffineOpen_mem_and_subset hyU₀
    have e0 : (Y.presheaf.germ U y hyU).hom ((Y.presheaf.map (homOfLE hUU₀).op).hom s₀) =
        (Y.presheaf.germ U₀ y hyU₀).hom s₀ := TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hUU₀) y hyU s₀
    change (Y.presheaf.germ U₀ y hyU₀).hom s₀ ∈ _
    rw [← e0]
    refine InvertibleIdealStalks.germ_mem_stalkIdeal_map_of_generalizations j a y ⟨U, hU⟩ hyU _ fun v hv hsp => ?_
    have h1 := hf ⟨v, hsp⟩
    rw [hB, ← e0] at h1
    have e1 : algebraMap (Y.presheaf.stalk y) (R ⟨v, hsp⟩)
        ((Y.presheaf.germ U y hyU).hom ((Y.presheaf.map (homOfLE hUU₀).op).hom s₀)) =
        (Y.presheaf.germ U (j.base v) hv).hom ((Y.presheaf.map (homOfLE hUU₀).op).hom s₀) :=
      congrArg (fun g => g.hom ((Y.presheaf.map (homOfLE hUU₀).op).hom s₀))
        (TopCat.Presheaf.germ_stalkSpecializes Y.presheaf hyU hsp)
    rw [e1] at h1
    rw [← hA v]
    exact Ideal.mem_map_of_mem _ h1
  · intro t
    rw [hB t]
    refine InvertibleIdealStalks.isInvertibleIdeal_of_map_ringEquiv (asIso (j.stalkMap t.1)).commRingCatIsoToRingEquiv _ ?_
    have h2 : IsInvertibleIdeal _ (stalkIdeal a t.1) := hinv t.1 t.2
    rw [← hA t.1] at h2
    exact h2

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
