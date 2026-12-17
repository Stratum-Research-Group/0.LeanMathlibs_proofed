import Desingularization.FunctorialResolution.TowerAppend.AppendTower
import Desingularization.FunctorialResolution.Ingredients.LocalCentersAndGlobalCenters
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.TowerExtension

noncomputable section

variable {k : Type u} [Field k] [PerfectField k] {j : ℕ} (R : FunctorialBlowupTower k j) (J : LocalCenterChoice R)

lemma singularImage_subset_nonRegularLocus (V : Desingularization.Functorial.Variety k) : R.singularImage V ⊆ Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme := by
  rintro _ ⟨y, hy, rfl⟩ hreg
  obtain ⟨Rg, hRg, hT⟩ := R.ok V
  obtain ⟨-, -, -, -, -, -, hiso⟩ := hT j
  have hyR : (R.T V).toBase j y ∈ Rg := (hRg _).2 hreg
  let y' : ((R.T V).toBase j ⁻¹ᵁ Rg : Scheme.Opens _) := ⟨y, hyR⟩
  haveI := hiso
  have h1 : IsIso (((R.T V).toBase j ∣_ Rg).stalkMap y') :=
    ((isIso_iff_isIso_stalkMap _).mp hiso).2 y'
  have h2 : IsIso (((R.T V).toBase j).stalkMap y) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap _ Rg y')).mp h1
  haveI := hreg
  exact hy (IsRegularLocalRing.of_ringEquiv (asIso (((R.T V).toBase j).stalkMap y)).commRingCatIsoToRingEquiv)

lemma isClosed_nonRegularLocus (V : Desingularization.Functorial.Variety k) : IsClosed (Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme) := by
  haveI := V.reduced
  haveI := V.locally_of_finite_type
  have hO : IsOpen {x : V.scheme | IsRegularLocalRing (V.scheme.presheaf.stalk x)} :=
    regularLocus_isOpen k V.scheme V.structureMap
  exact hO.isClosed_compl

lemma fst_eq_of_snd_eq_closedPoint {Y X : Scheme.{u}} (p : Y ⟶ X) (x : X) (w : ↥(pullback p (X.fromSpecStalk x)))
    (hw : pullback.snd p (X.fromSpecStalk x) w = IsLocalRing.closedPoint (X.presheaf.stalk x)) :
    p (pullback.fst p (X.fromSpecStalk x) w) = x := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hw, Scheme.fromSpecStalk_closedPoint]

private lemma support_iInf_subset_iUnion {X : Scheme.{u}} {ι : Type*} [Finite ι] (I : ι → X.IdealSheafData) :
    ((⨅ i, I i).support : Set X) ⊆ ⋃ i, ((I i).support : Set X) := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, ((⨅ i ∈ s, I i).support : Set X) ⊆ ⋃ i ∈ s, ((I i).support : Set X) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.iInf_insert]
      have hle : I a * (⨅ i ∈ s, I i) ≤ I a ⊓ ⨅ i ∈ s, I i :=
        Scheme.IdealSheafData.le_def.mpr fun U => Ideal.mul_le_inf
      intro x hx
      have hx' := Scheme.IdealSheafData.support_antitone hle hx
      rw [Scheme.IdealSheafData.support_mul] at hx'
      rcases hx' with hx' | hx'
      · exact Set.mem_biUnion (Finset.mem_insert_self a s) hx'
      · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ih hx')
        exact Set.mem_biUnion (Finset.mem_insert_of_mem hi) hxi
  have h := key Finset.univ
  simp only [Finset.mem_univ, iInf_true, Set.iUnion_true] at h
  exact h

private lemma quasiCompact_subschemeι_comp {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y) (hf : QuasiCompact f) :
    QuasiCompact (I.subschemeι ≫ f) := inferInstance

lemma gluedCenter_support_subset (hOK : J.IsAdmissible) (V : Desingularization.Functorial.Variety k) :
    ((globalCenter R J V).support : Set ((R.T V).stage j)) ⊆ (R.T V).toBase j ⁻¹' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme := by
  have hZ : IsClosed ((R.T V).toBase j ⁻¹' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme) :=
    (isClosed_nonRegularLocus V).preimage ((R.T V).toBase j).continuous
  haveI : IsNoetherian V.scheme := SmoothBaseChangeOfTower.variety_noetherian V
  haveI : Finite {ξ // R.IsGenericSingularPoint V ξ} := (SmoothBaseChangeOfTower.finite_genericSingular R V).to_subtype
  unfold globalCenter
  refine (support_iInf_subset_iUnion _).trans (Set.iUnion_subset fun ξ => ?_)
  obtain ⟨ξ, hξ⟩ := ξ
  have hres := (hOK V ξ hξ).1
  have hsing := singularImage_subset_nonRegularLocus R V hξ.1
  generalize J V ξ hξ = I at hres ⊢
  haveI : QuasiCompact (V.scheme.fromSpecStalk ξ) := quasiCompact_of_compactSpace _
  have hf : QuasiCompact (pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ) : R.localScheme V ξ ⟶ _) := by
    show QuasiCompact (pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ))
    infer_instance
  rw [@Scheme.Hom.support_ker _ _ _ (quasiCompact_subschemeι_comp I _ hf)]
  refine hZ.closure_subset_iff.mpr ?_
  rintro _ ⟨t, rfl⟩
  have ht : I.subschemeι t ∈ (I.support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨t, rfl⟩
  have hfst := fst_eq_of_snd_eq_closedPoint ((R.T V).toBase j) ξ _ (hres ht)
  show ((R.T V).toBase j) (pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ) (I.subschemeι t)) ∈ Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme
  rw [hfst]
  exact hsing

lemma gluedCenter_isNowhereDense (hOK : J.IsAdmissible) (V : Desingularization.Functorial.Variety k) : IsNowhereDense ((globalCenter R J V).support : Set ((R.T V).stage j)) := by
  obtain ⟨Rg, hRg, hT⟩ := R.ok V
  obtain ⟨-, -, -, -, -, hd, -⟩ := hT j
  have hsub : ((globalCenter R J V).support : Set ((R.T V).stage j)) ⊆
      (((TopologicalSpace.Opens.map ((R.T V).toBase j).base).obj Rg : TopologicalSpace.Opens _) : Set ((R.T V).stage j))ᶜ := by
    intro x hx hxR
    have h1 := gluedCenter_support_subset R J hOK V hx
    exact h1 ((hRg _).1 hxR)
  have hnd : IsNowhereDense
      (((TopologicalSpace.Opens.map ((R.T V).toBase j).base).obj Rg : TopologicalSpace.Opens _) : Set ((R.T V).stage j))ᶜ := by
    rw [(TopologicalSpace.Opens.isOpen _).isClosed_compl.isNowhereDense_iff, interior_compl, hd.closure_eq, Set.compl_univ]
  exact hnd.mono hsub

lemma exists_blowup (V : Desingularization.Functorial.Variety k) : ∃ (Y : Scheme.{u}) (π : Y ⟶ (R.T V).stage j), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π (globalCenter R J V) := by
  exact Blowup.exists_isBlowupAlongIdealSheaf _ _

def blowupScheme (V : Desingularization.Functorial.Variety k) : Scheme.{u} := Classical.choose (exists_blowup R J V)

def blowupProj (V : Desingularization.Functorial.Variety k) : blowupScheme R J V ⟶ (R.T V).stage j := Classical.choose (Classical.choose_spec (exists_blowup R J V))

lemma isBlowup_blowupProj (V : Desingularization.Functorial.Variety k) : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (blowupProj R J V) (globalCenter R J V) := by
  exact Classical.choose_spec (Classical.choose_spec (exists_blowup R J V))

abbrev extendedTower (V : Desingularization.Functorial.Variety k) : Desingularization.Functorial.BlowupTower V.scheme := TowerAppend.appendTower (blowupProj R J V) (globalCenter R J V) (isBlowup_blowupProj R J V)

variable {R J}

lemma extendedTower_structureMap_of_le (V : Desingularization.Functorial.Variety k) {i : ℕ} (h : i ≤ j) : (extendedTower R J V).toBase i = (TowerAppend.appendIsoOfLe h).hom ≫ (R.T V).toBase i := by
  exact TowerAppend.appendStructureMap_of_le _ h

lemma extendedTower_structureMap_of_not_le (V : Desingularization.Functorial.Variety k) {i : ℕ} (h : ¬ i ≤ j) :
    (extendedTower R J V).toBase i = (TowerAppend.appendIsoOfNotLe h).hom ≫ blowupProj R J V ≫ (R.T V).toBase j := by
  exact TowerAppend.appendStructureMap_of_not_le _ h

lemma extendedTower_proj_of_lt (V : Desingularization.Functorial.Variety k) {i : ℕ} (h : i < j) :
    (extendedTower R J V).blowupMap i = (TowerAppend.appendIsoOfLe h).hom ≫ (R.T V).blowupMap i ≫ (TowerAppend.appendIsoOfLe h.le).inv := by
  exact TowerAppend.appendProj_of_lt _ h

lemma extendedTower_proj_self (V : Desingularization.Functorial.Variety k) :
    (extendedTower R J V).blowupMap j = (TowerAppend.appendIsoOfNotLe (by omega : ¬ j + 1 ≤ j)).hom ≫ blowupProj R J V ≫ (TowerAppend.appendIsoOfLe le_rfl).inv := by
  exact TowerAppend.appendProj_self _

lemma extendedTower_proj_of_gt (V : Desingularization.Functorial.Variety k) {i : ℕ} (h : j < i) :
    (extendedTower R J V).blowupMap i = (TowerAppend.appendIsoOfNotLe (by omega : ¬ i + 1 ≤ j)).hom ≫ (TowerAppend.appendIsoOfNotLe (by omega)).inv := by
  exact TowerAppend.appendProj_of_gt _ h

lemma extendedTower_center_of_lt (V : Desingularization.Functorial.Variety k) {i : ℕ} (h : i < j) :
    (extendedTower R J V).center i = ((R.T V).center i).comap (TowerAppend.appendIsoOfLe h.le).hom := by
  exact TowerAppend.appendCenter_of_lt _ h

lemma extendedTower_center_self (V : Desingularization.Functorial.Variety k) : (extendedTower R J V).center j = (globalCenter R J V).comap (TowerAppend.appendIsoOfLe le_rfl).hom := by
  exact TowerAppend.appendCenter_self _

lemma extendedTower_center_of_gt (V : Desingularization.Functorial.Variety k) {i : ℕ} (h : j < i) : (extendedTower R J V).center i = ⊤ := by
  exact (TowerAppend.appendCenter_of_gt _ h).trans (Scheme.IdealSheafData.comap_top _)

lemma isLocallyNoetherian_towerScheme (V : Desingularization.Functorial.Variety k) : IsLocallyNoetherian ((R.T V).stage j) := by
  haveI : IsNoetherian V.scheme := SmoothBaseChangeOfTower.variety_noetherian V
  haveI := SmoothBaseChangeOfTower.tower_proper R V
  exact LocallyOfFiniteType.isLocallyNoetherian ((R.T V).toBase j)

variable (R J)

private lemma isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U W : Y.Opens} (hUW : U ≤ W)
    [IsIso (f ∣_ W)] : IsIso (f ∣_ U) := by
  have e : W.ι ''ᵁ (W.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hUW
  have h1 : IsIso ((f ∣_ W) ∣_ (W.ι ⁻¹ᵁ U)) := inferInstance
  have h2 := ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f W (W.ι ⁻¹ᵁ U))).mp h1
  rw [e] at h2
  exact h2

lemma blowup_comp_admissible (hBR : Ingredients.BlowupOfReducedIsReducedAndDense.{u}) (hOK : J.IsAdmissible) (V : Desingularization.Functorial.Variety k) (Rg : V.scheme.Opens)
    (hR : ∀ x : V.scheme, x ∈ Rg ↔ IsRegularLocalRing (V.scheme.presheaf.stalk x)) :
    IsProper (blowupProj R J V ≫ (R.T V).toBase j) ∧ IsReduced (blowupScheme R J V) ∧
      Dense (((blowupProj R J V ≫ (R.T V).toBase j) ⁻¹ᵁ Rg : (blowupScheme R J V).Opens) : Set (blowupScheme R J V)) ∧
      IsIso ((blowupProj R J V ≫ (R.T V).toBase j) ∣_ Rg) := by
  haveI := isLocallyNoetherian_towerScheme (R := R) V
  have hπ := isBlowup_blowupProj R J V
  haveI : IsProper (blowupProj R J V) := Blowup.isProper_of_isBlowupAlongIdealSheaf hπ
  haveI := SmoothBaseChangeOfTower.tower_proper R V
  obtain ⟨hred, hdense⟩ := hBR _ _ _ _ hπ (SmoothBaseChangeOfTower.tower_reduced R V)
  obtain ⟨Rg', hRg', hT⟩ := R.ok V
  obtain ⟨-, -, -, -, -, hd, hiso⟩ := hT j
  have hRR : Rg = Rg' := TopologicalSpace.Opens.ext (Set.ext fun x => (hR x).trans (hRg' x).symm)
  subst hRR
  haveI hoff : IsIso (blowupProj R J V ∣_ (globalCenter R J V).support.compl) :=
    Blowup.blowupIsIsoOffCenter _ _ _ _ hπ
  have hOS : (R.T V).toBase j ⁻¹ᵁ Rg ≤ (globalCenter R J V).support.compl := by
    intro x hxO hxS
    exact gluedCenter_support_subset R J hOK V hxS ((hR _).1 hxO)
  have hπO : IsIso (blowupProj R J V ∣_ ((R.T V).toBase j ⁻¹ᵁ Rg)) := isIso_morphismRestrict_of_le _ hOS
  refine ⟨inferInstance, hred, ?_, ?_⟩
  · have hdO : Dense (((R.T V).toBase j ⁻¹ᵁ Rg : ((R.T V).stage j).Opens) : Set ((R.T V).stage j)) := hd
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨t0, ht0U, ht0W⟩ := hdense.inter_open_nonempty U hU hne
    let Wo := blowupProj R J V ⁻¹ᵁ (globalCenter R J V).support.compl
    have hg : IsOpenImmersion (Wo.ι ≫ blowupProj R J V) := by
      rw [← morphismRestrict_ι]
      infer_instance
    have hU' : IsOpen (Wo.ι ⁻¹' U) := hU.preimage Wo.ι.continuous
    have himg : IsOpen ((Wo.ι ≫ blowupProj R J V) '' (Wo.ι ⁻¹' U)) :=
      (Wo.ι ≫ blowupProj R J V).isOpenEmbedding.isOpenMap _ hU'
    have hne' : ((Wo.ι ≫ blowupProj R J V) '' (Wo.ι ⁻¹' U)).Nonempty :=
      ⟨_, (⟨t0, ht0W⟩ : Wo), ht0U, rfl⟩
    obtain ⟨z, ⟨t', ht'U, rfl⟩, hzO⟩ := hdO.inter_open_nonempty _ himg hne'
    exact ⟨Wo.ι t', ht'U, hzO⟩
  · rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hπO hiso

lemma isAdmissible_extendedTower (hBR : Ingredients.BlowupOfReducedIsReducedAndDense.{u}) (hOK : J.IsAdmissible) (V : Desingularization.Functorial.Variety k) : IsAdmissibleTowerOfLength V (extendedTower R J V) (j + 1) := by
  obtain ⟨Rg, hRg, hT⟩ := R.ok V
  refine ⟨Rg, hRg, fun i => ?_⟩
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨hs, hnd, -, hpr, hred, hd, hiso⟩ := hT i
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := TowerAppend.admissible_transport_iso
      (TowerAppend.appendIsoOfLe (T := R.T V) (B := blowupScheme R J V) h.le) ((R.T V).toBase i) Rg _
      ((R.T V).center i) hs hnd hpr hred hd hiso
    rw [extendedTower_center_of_lt V h, extendedTower_structureMap_of_le V h.le]
    exact ⟨a1, a2, fun hi => absurd hi (by omega), a3, a4, a5, a6⟩
  · subst h
    obtain ⟨-, -, -, hpr, hred, hd, hiso⟩ := hT i
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := TowerAppend.admissible_transport_iso
      (TowerAppend.appendIsoOfLe (T := R.T V) (B := blowupScheme R J V) (le_refl i)) ((R.T V).toBase i) Rg _
      (globalCenter R J V) (gluedCenter_support_subset R J hOK V) (gluedCenter_isNowhereDense R J hOK V)
      hpr hred hd hiso
    rw [extendedTower_center_self V, extendedTower_structureMap_of_le V le_rfl]
    exact ⟨a1, a2, fun hi => absurd hi (by omega), a3, a4, a5, a6⟩
  · obtain ⟨h1, h2, h3, h4⟩ := blowup_comp_admissible R J hBR hOK V Rg hRg
    have hnl : ¬ i ≤ j := by omega
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := TowerAppend.admissible_transport_iso
      (TowerAppend.appendIsoOfNotLe (T := R.T V) (B := blowupScheme R J V) hnl) (blowupProj R J V ≫ (R.T V).toBase j) Rg
      (Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme) ⊤ (by simp) (by simp [isNowhereDense_empty])
      h1 h2 h3 h4
    rw [Scheme.IdealSheafData.comap_top] at a1 a2
    rw [extendedTower_center_of_gt V h, extendedTower_structureMap_of_not_le V hnl]
    exact ⟨a1, a2, fun _ => rfl, a3, a4, a5, a6⟩

end

end Desingularization.FunctorialResolution.TowerExtension
