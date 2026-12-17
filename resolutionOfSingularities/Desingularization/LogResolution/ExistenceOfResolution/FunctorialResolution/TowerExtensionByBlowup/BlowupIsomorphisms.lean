import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupIsomorphisms
universe u

open AlgebraicGeometry CategoryTheory

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isLocallyPrincipalNonZeroDivisor_top (X : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hU, hx, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨⟨U, hU⟩, 1, hx, Submonoid.one_mem _, ?_⟩
  rw [Scheme.IdealSheafData.ideal_top]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_iso_of_top {X A : Scheme.{u}} (e : A ≅ X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong e.hom (⊤ : X.IdealSheafData) := by
  refine ⟨?_, fun W g _ => ⟨g ≫ e.inv, by simp, fun h hh => by simp [← hh]⟩⟩
  rw [Scheme.IdealSheafData.comap_top]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isLocallyPrincipalNonZeroDivisor_top A

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_iso_conj {X X' A A' : Scheme.{u}} {π : A ⟶ X} {I : X.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (e1 : A' ≅ A) (e0 : X' ≅ X) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (e1.hom ≫ π ≫ e0.inv) (I.comap e0.hom) := by
  have key : ∀ {P Q : Scheme.{u}} (e : P ≅ Q) (J : Q.IdealSheafData),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor J → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap e.hom) := by
    intro P Q e J hJ x
    obtain ⟨U, f, hx, hf, hU⟩ := hJ (e.hom x)
    obtain ⟨V, rfl, hxV⟩ : ∃ V : P.affineOpens,
        (⟨e.hom ''ᵁ V.1, V.2.image_of_isOpenImmersion e.hom⟩ : Q.affineOpens) = U ∧ x ∈ V.1 := by
      refine ⟨⟨e.hom ⁻¹ᵁ U.1, U.2.preimage e.hom⟩, Subtype.ext ?_, hx⟩
      show e.hom ''ᵁ (e.hom ⁻¹ᵁ U.1) = U.1
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, top_inf_eq]
    let φ := (e.hom.appIso V.1).commRingCatIsoToRingEquiv
    refine ⟨V, φ f, hxV, ?_, ?_⟩
    · rw [mem_nonZeroDivisors_iff] at hf ⊢
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · have := hf.1 (φ.symm z) (by apply φ.injective; simpa using hz)
        simpa using congrArg φ this
      · have := hf.2 (φ.symm z) (by apply φ.injective; simpa using hz)
        simpa using congrArg φ this
    · rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, hU]
      have : (CommRingCat.Hom.hom (e.hom.appIso V.1).inv) = (φ.symm : _ →+* _) := rfl
      rw [this, Ideal.comap_coe, Ideal.comap_symm, Ideal.map_span, Set.image_singleton]
  obtain ⟨hE, hU⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← Scheme.IdealSheafData.comap_comp]
    have : (e1.hom ≫ π ≫ e0.inv) ≫ e0.hom = e1.hom ≫ π := by simp
    rw [this, Scheme.IdealSheafData.comap_comp]
    exact key e1 _ hE
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨h0, hh0, huniq⟩ := hU W (g ≫ e0.hom) hg
    refine ⟨h0 ≫ e1.inv, ?_, ?_⟩
    · simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% hh0]
      simp
    · intro h hh
      have : h ≫ e1.hom = h0 := huniq _ (by rw [← hh]; simp)
      rw [← this]
      simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isIso_restrict_of_disjoint_support {X A : Scheme.{u}} {π : A ⟶ X} {I : X.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (O : X.Opens) (hO : ∀ x ∈ O, x ∉ I.support) : IsIso (π ∣_ O) := by
  obtain ⟨-, hU⟩ := h
  have htop : I.comap O.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext x
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact hO _ x.2
  obtain ⟨h, hh, -⟩ := hU _ O.ι (by rw [htop]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isLocallyPrincipalNonZeroDivisor_top _)
  have hr : Set.range h ⊆ Set.range (π ⁻¹ᵁ O).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show π (h y) ∈ O
    rw [← Scheme.Hom.comp_apply, hh]
    exact y.2
  have hk : IsOpenImmersion.lift (π ⁻¹ᵁ O).ι h hr ≫ (π ⁻¹ᵁ O).ι = h := IsOpenImmersion.lift_fac _ _ _
  have hec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap ((π ⁻¹ᵁ O).ι ≫ π)) := by
    rw [← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp, htop, Scheme.IdealSheafData.comap_top]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isLocallyPrincipalNonZeroDivisor_top _
  obtain ⟨h', -, hu'⟩ := hU _ _ hec
  refine ⟨⟨IsOpenImmersion.lift (π ⁻¹ᵁ O).ι h hr, ?_, ?_⟩⟩
  · rw [← cancel_mono (π ⁻¹ᵁ O).ι, Category.assoc, hk, Category.id_comp]
    have e1 := hu' ((π ∣_ O) ≫ h) (by
      show ((π ∣_ O) ≫ h) ≫ π = (π ⁻¹ᵁ O).ι ≫ π
      rw [Category.assoc, hh, morphismRestrict_ι])
    have e2 := hu' (π ⁻¹ᵁ O).ι rfl
    rw [e1, e2]
  · rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hk, hh, Category.id_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.dense_preimage_of_isBlowupAlong {X A : Scheme.{u}} {π : A ⟶ X} {I : X.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (hd : Dense (π ⁻¹' (I.support : Set X)ᶜ)) {S : Set X} (hS : Dense S) :
    Dense (π ⁻¹' S) := by
  let O : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  have : IsIso (π ∣_ O) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isIso_restrict_of_disjoint_support h O (fun x hx => hx)
  have hopen : IsOpenMap ((π ⁻¹ᵁ O).ι ≫ π) := by
    rw [← morphismRestrict_ι]
    exact ((π ∣_ O) ≫ O.ι).isOpenEmbedding.isOpenMap
  have hsub : π ⁻¹' (I.support : Set X)ᶜ ⊆ closure (π ⁻¹' S) := by
    intro a ha
    rw [mem_closure_iff]
    intro N hN haN
    obtain ⟨_, ⟨p, hp, rfl⟩, hps⟩ := hS.inter_open_nonempty _
      (hopen _ (hN.preimage (π ⁻¹ᵁ O).ι.continuous)) ⟨_, ⟨⟨a, ha⟩, haN, rfl⟩⟩
    exact ⟨_, hp, by simpa using hps⟩
  exact dense_closure.mp (hd.mono hsub)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.hom_ext_of_dense_isIso_restrict {Y' Y X X' : Scheme.{u}} (p : Y ⟶ X) [IsSeparated p] (R : X.Opens) [IsIso (p ∣_ R)]
    (q : Y' ⟶ X') (f : X' ⟶ X) [AlgebraicGeometry.IsReduced Y'] (U : Y'.Opens) (hU : Dense (U : Set Y'))
    (hUR : ∀ y ∈ U, f (q y) ∈ R) {h1 h2 : Y' ⟶ Y} (e1 : h1 ≫ p = q ≫ f) (e2 : h2 ≫ p = q ≫ f) : h1 = h2 := by
  have : IsDominant U.ι := Opens.isDominant_ι hU
  refine ext_of_isDominant_of_isSeparated p (e1.trans e2.symm) U.ι ?_
  have hr : ∀ {h : Y' ⟶ Y}, h ≫ p = q ≫ f → Set.range (U.ι ≫ h) ⊆ Set.range (p ⁻¹ᵁ R).ι := by
    intro h he
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show p (h (U.ι y)) ∈ R
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]
    exact hUR _ y.2
  have key : IsOpenImmersion.lift _ _ (hr e1) = IsOpenImmersion.lift _ _ (hr e2) := by
    rw [← cancel_mono (p ∣_ R), ← cancel_mono R.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc, e1, e2]
  rw [← IsOpenImmersion.lift_fac (p ⁻¹ᵁ R).ι _ (hr e1), ← IsOpenImmersion.lift_fac (p ⁻¹ᵁ R).ι _ (hr e2), key]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_ker_subset_of_range_subset {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] {Z : Set Y} (hZ : IsClosed Z)
    (hf : Set.range f ⊆ Z) : (f.ker.support : Set Y) ⊆ Z := by
  rw [Scheme.Hom.support_ker]
  exact closure_minimal hf hZ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_inf_subset_union {X : Scheme.{u}} (I J : X.IdealSheafData) :
    ((I ⊓ J).support : Set X) ⊆ (I.support : Set X) ∪ J.support := by
  have hle : I * J ≤ I ⊓ J := Scheme.IdealSheafData.le_def.mpr fun U => by
    simp only [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_inf, Pi.mul_apply, Pi.inf_apply]
    exact Ideal.mul_le_inf
  intro x hx
  have hx' : x ∈ (I * J).support := Scheme.IdealSheafData.support_antitone hle hx
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup] at hx'
  exact hx'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_finset_inf_subset {X : Scheme.{u}} {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData)
    {Z : Set X} (hI : ∀ i, ((I i).support : Set X) ⊆ Z) : ((s.inf I).support : Set X) ⊆ Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.support_top]
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_inf_subset_union _ _).trans (Set.union_subset (hI a) ih)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_iInf_subset {X : Scheme.{u}} {ι : Type*} [Finite ι] (I : ι → X.IdealSheafData)
    {Z : Set X} (hI : ∀ i, ((I i).support : Set X) ⊆ Z) : ((⨅ i, I i).support : Set X) ⊆ Z := by
  cases nonempty_fintype ι
  rw [← Finset.inf_univ_eq_iInf]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.support_finset_inf_subset _ _ hI

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_of_isIso_restrict {Y X : Scheme.{u}} (p : Y ⟶ X) (U : X.Opens) (hiso : IsIso (p ∣_ U))
    (y : Y) (hy : p y ∈ U) (hreg : IsRegularLocalRing (X.presheaf.stalk (p y))) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  have h1 : (MorphismProperty.isomorphisms _) ((p ∣_ U).stalkMap ⟨y, hy⟩) :=
    ((isIso_iff_isIso_stalkMap (p ∣_ U)).mp hiso).2 ⟨y, hy⟩
  have h2 := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap p U ⟨y, hy⟩)).mp h1
  have : IsIso (p.stalkMap y) := h2
  exact IsRegularLocalRing.of_ringEquiv (asIso (p.stalkMap y)).commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isRegularLocalRing_iff_of_isIso_stalkMap {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)] :
    IsRegularLocalRing (B.presheaf.stalk (f a)) ↔ IsRegularLocalRing (A.presheaf.stalk a) :=
  ⟨fun _ => IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv,
    fun _ => IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hx, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk hU hx]
  change Flat (Spec.map (X.presheaf.germ U x hx) ≫ hU.fromSpec)
  have : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
    have := hU.isLocalization_stalk ⟨x, hx⟩
    have : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
      IsLocalization.flat _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    exact this
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  exact Flat.comp _ _

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.stalkMap_injective_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    Function.Injective (f.stalkMap x) := by
  have hf := Flat.stalkMap f x
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := hf
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y.presheaf.stalk (f x)) (B := X.presheaf.stalk x)
  exact FaithfulSMul.algebraMap_injective _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isIso_stalkMap_of_flat_surjectiveOnStalks {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [SurjectiveOnStalks f] (x : X) :
    IsIso (f.stalkMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.stalkMap_injective_of_flat f x, SurjectiveOnStalks.stalkMap_surjective f x⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupIsomorphisms
