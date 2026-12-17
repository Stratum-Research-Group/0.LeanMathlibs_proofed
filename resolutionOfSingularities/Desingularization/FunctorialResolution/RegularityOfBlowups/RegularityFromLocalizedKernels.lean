import Desingularization.FunctorialResolution.Ingredients.LocalCentersAndGlobalCenters
import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.LocalKernelBound
import Desingularization.FunctorialResolution.FlatPullbacks.StalkMapsOfFlatPreimmersions
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.RegularityOfBlowups

lemma regular_iff_of_isIso_stalkMap {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)] :
    IsRegularLocalRing (B.presheaf.stalk (f a)) ↔ IsRegularLocalRing (A.presheaf.stalk a) := by
  let e : B.presheaf.stalk (f a) ≃+* A.presheaf.stalk a :=
    (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩

instance flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk (hU := hU) hxU]
  dsimp only [IsAffineOpen.fromSpecStalk]
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    have : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
      IsLocalization.flat _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    exact this
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have : Flat hU.fromSpec := inferInstance
  exact MorphismProperty.comp_mem _ _ _ ‹Flat (Spec.map _)› this

lemma isIso_stalkMap_of_flat_preimmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [IsPreimmersion f] (x : X) :
    IsIso (f.stalkMap x) := by
  exact FlatPullbacks.flat_preimmersion_stalkMap_isIso f x

lemma ker_ideal_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) [hf : QuasiCompact f] (U : Y.affineOpens)
    (h : ∀ x : X, f x ∉ U.1) : f.ker.ideal U = ⊤ := by
  rw [Scheme.Hom.ker_apply]
  have hU : f ⁻¹ᵁ U.1 = ⊥ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact h x
  have : Subsingleton Γ(X, f ⁻¹ᵁ U.1) := by rw [hU]; infer_instance
  rw [Ideal.eq_top_iff_one, RingHom.mem_ker]
  exact Subsingleton.elim _ _

lemma notMem_support_iInf {X : Scheme.{u}} {ι : Type*} [Finite ι] (I : ι → X.IdealSheafData)
    (U : X.affineOpens) (x : X) (hx : x ∈ U.1) (h : ∀ i, (I i).ideal U = ⊤) : x ∉ (⨅ i, I i).support := by
  intro hmem
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx] at hmem
  have htop : (⨅ i, I i).ideal U = ⊤ := by
    rw [Scheme.IdealSheafData.ideal_iInf]
    simp [iInf_apply, h]
  rw [htop, Submodule.top_coe, Scheme.zeroLocus_univ] at hmem
  exact hmem hx

lemma fiber_eq_of_closed_support {X V : Scheme.{u}} (p : X ⟶ V) (ξ : V) (I : (pullback p (V.fromSpecStalk ξ)).IdealSheafData)
    (hI : (I.support : Set _) ⊆
      pullback.snd p (V.fromSpecStalk ξ) ⁻¹' {IsLocalRing.closedPoint (V.presheaf.stalk ξ)})
    (q : I.subscheme) : p ((I.subschemeι ≫ pullback.fst p (V.fromSpecStalk ξ)) q) = ξ := by
  have hq : I.subschemeι q ∈ (I.support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨q, rfl⟩
  have h1 := hI hq
  simp only [Set.mem_preimage] at h1
  rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, h1,
    Scheme.fromSpecStalk_closedPoint]

lemma regular_off_center {X Y : Scheme.{u}} (β : Y ⟶ X) (c : X.IdealSheafData) (hβ : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong β c) (y : Y)
    (hz : β y ∉ c.support) (hreg : IsRegularLocalRing (X.presheaf.stalk (β y))) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  have hiso : IsIso (β ∣_ c.support.compl) :=
    Desingularization.Blowup.blowupIsIsoOffCenter X Y β c hβ
  have hy : y ∈ β ⁻¹ᵁ c.support.compl := hz
  let y' : (β ⁻¹ᵁ c.support.compl : Scheme) := ⟨y, hy⟩
  have e1 : (β ⁻¹ᵁ c.support.compl).ι y' = y := Scheme.Opens.ι_apply _ _
  have e3 : Scheme.Opens.ι c.support.compl ((β ∣_ c.support.compl) y') = β y := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, e1]
  have r1 := regular_iff_of_isIso_stalkMap (β ⁻¹ᵁ c.support.compl).ι y'
  have r2 := regular_iff_of_isIso_stalkMap (β ∣_ c.support.compl) y'
  have r3 := regular_iff_of_isIso_stalkMap (Scheme.Opens.ι c.support.compl) ((β ∣_ c.support.compl) y')
  rw [e1] at r1
  rw [e3] at r3
  exact r1.2 (r2.1 (r3.1 hreg))

lemma regular_of_localized_blowup {X V Y B : Scheme.{u}} (p : X ⟶ V) (ξ : V) (β : Y ⟶ X) (c : X.IdealSheafData)
    (hβ : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong β c) (πB : B ⟶ pullback p (V.fromSpecStalk ξ))
    (hB : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong πB (c.comap (pullback.fst p (V.fromSpecStalk ξ))))
    (hreg : ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)) (y : Y) (hy : p (β y) = ξ) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  have hP : IsBlowupAlong (pullback.snd β (pullback.fst p (V.fromSpecStalk ξ)))
      (c.comap (pullback.fst p (V.fromSpecStalk ξ))) :=
    isBlowup_pullback_of_flat X (pullback p (V.fromSpecStalk ξ)) Y β c
      (pullback.fst p (V.fromSpecStalk ξ)) hβ
  obtain ⟨e, -⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso hB hP
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := V.fromSpecStalk ξ)
    (β y) (IsLocalRing.closedPoint _) (by rw [Scheme.fromSpecStalk_closedPoint]; exact hy)
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := β) (g := pullback.fst p (V.fromSpecStalk ξ)) y z hz1.symm
  have := isIso_stalkMap_of_flat_preimmersion (pullback.fst β (pullback.fst p (V.fromSpecStalk ξ))) w
  have r1 := regular_iff_of_isIso_stalkMap (pullback.fst β (pullback.fst p (V.fromSpecStalk ξ))) w
  rw [hw1] at r1
  have r2 := regular_iff_of_isIso_stalkMap e.hom (e.inv w)
  have hw : e.hom (e.inv w) = w := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  rw [hw] at r2
  exact r1.2 (r2.2 (hreg _))

end Desingularization.FunctorialResolution.RegularityOfBlowups

namespace Desingularization.FunctorialResolution

open RegularityOfBlowups

theorem singular_locus_closed : Ingredients.SingularLocusClosed.{u} := by
  intro k _ _ p _ _ j R V
  exact SmoothBaseChangeOfTower.singularLocus_closed R V

private lemma isBlowupAlong_comp_iso {X X' Z : Scheme.{u}} (e : X' ≅ X) (π : Z ⟶ X')
    (I : X.IdealSheafData) (h : IsBlowupAlong π (I.comap e.hom)) : IsBlowupAlong (π ≫ e.hom) I := by
  refine ⟨?_, fun W g hg => ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · have hg' : IsLocallyGeneratedByNonZeroDivisor ((I.comap e.hom).comap (g ≫ e.inv)) := by
      rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, e.inv_hom_id, Category.comp_id]
      exact hg
    obtain ⟨t, ht, hu⟩ := h.2 W (g ≫ e.inv) hg'
    refine ⟨t, ?_, fun t' (ht' : t' ≫ π ≫ e.hom = g) => hu t' ?_⟩
    · show t ≫ π ≫ e.hom = g
      rw [← Category.assoc, ht, Category.assoc, e.inv_hom_id, Category.comp_id]
    · show t' ≫ π = g ≫ e.inv
      rw [← ht', Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]

theorem regularity_of_blowups_of_localized_kernels (h2 : Ingredients.GlobalCenterRestrictsToLocal.{u}) : Ingredients.ExtendedTowerSingularLocusDrops.{u} := by
  intro k _ _ p _ _ j R J R' hC hA hE V
  obtain ⟨e, he1, -, -, he4⟩ := hE V
  have : IsNoetherian V.scheme := SmoothBaseChangeOfTower.variety_noetherian V
  obtain ⟨β, hβeq⟩ : ∃ β, β = (R'.T V).blowupMap j ≫ (e j le_rfl).hom := ⟨_, rfl⟩
  have hβ : IsBlowupAlong β (globalCenter R J V) := by
    have h0 := (R'.T V).isBlowup j
    rw [he4] at h0
    rw [hβeq]
    exact isBlowupAlong_comp_iso (e j le_rfl) _ _ h0
  have hcomp : (R'.T V).toBase (j + 1) = β ≫ (R.T V).toBase j := by
    rw [hβeq, ← (R'.T V).blowupMap_comp_toBase j, ← he1 j le_rfl, Category.assoc]
  refine ⟨?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    rw [hcomp, Scheme.Hom.comp_apply]
    by_contra hx
    apply hy
    have hzreg : IsRegularLocalRing (((R.T V).stage j).presheaf.stalk (β y)) := by
      by_contra hn
      have hmem : (R.T V).toBase j (β y) ∈
          (R.T V).toBase j '' nonRegularLocus ((R.T V).stage j) := ⟨β y, hn, rfl⟩
      exact hx hmem
    refine regular_off_center β (globalCenter R J V) hβ y ?_ hzreg
    have hS := SmoothBaseChangeOfTower.singularLocus_closed R V
    have hO : IsOpen ((R.T V).toBase j ⁻¹' (R.singularImage V)ᶜ) :=
      hS.isOpen_compl.preimage ((R.T V).toBase j).continuous
    have hzO : β y ∈ (R.T V).toBase j ⁻¹' (R.singularImage V)ᶜ := hx
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, hUO⟩ :=
      ((R.T V).stage j).isBasis_affineOpens.exists_subset_of_mem_open hzO hO
    have hfin : Finite {ξ : V.scheme // R.IsGenericSingularPoint V ξ} :=
      (SmoothBaseChangeOfTower.finite_genericSingular R V).to_subtype
    refine notMem_support_iInf (fun ξ : {ξ : V.scheme // R.IsGenericSingularPoint V ξ} =>
      Scheme.Hom.ker ((J V ξ.1 ξ.2).subschemeι ≫
        pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ.1))) ⟨U, hU⟩ (β y) hzU
      (fun ξ => ?_)
    have hqc := SmoothBaseChangeOfTower.quasiCompact_localized_closedImmersion
      ((R.T V).toBase j) ξ.1 (J V ξ.1 ξ.2)
    refine @ker_ideal_eq_top _ _ _ hqc ⟨U, hU⟩ (fun q hq => ?_)
    have hq' := fiber_eq_of_closed_support ((R.T V).toBase j) ξ.1 (J V ξ.1 ξ.2) (hA V ξ.1 ξ.2).1 q
    have hmem : (R.T V).toBase j (((J V ξ.1 ξ.2).subschemeι ≫
        pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ.1)) q) ∈ R.singularImage V := by
      exact Eq.mpr (congrArg (fun t => t ∈ R.singularImage V) hq') ξ.2.1
    exact (hUO hq) hmem
  · intro ξ hξ hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    rw [hcomp, Scheme.Hom.comp_apply] at hyx
    obtain ⟨B, πB, hB, hreg⟩ := (hA V ξ hξ).2
    rw [← h2 k p j R J hC hA V ξ hξ] at hB
    exact hy (regular_of_localized_blowup ((R.T V).toBase j) ξ β (globalCenter R J V) hβ πB hB hreg y hyx)

end Desingularization.FunctorialResolution
