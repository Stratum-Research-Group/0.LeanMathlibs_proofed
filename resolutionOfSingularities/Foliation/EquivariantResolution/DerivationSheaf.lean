import Mathlib
import Foliation.EquivariantResolution.DerivationSheafStatement
import Foliation.EquivariantResolution.ElementaryDerivation

universe u

open AlgebraicGeometry CategoryTheory Opposite

set_option linter.style.haveILetI false

namespace Foliation.EquivariantResolution

open Statement

section Glue

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

theorem sections_ext_of_affineBasis {B : X.affineOpens → Prop}
    (hB : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 → ∃ W : X.affineOpens, B W ∧ x ∈ W.1 ∧ W.1 ≤ V.1)
    (V : X.affineOpens) (s t : Γ(X, V.1))
    (h : ∀ W, B W → ∀ hW : W.1 ≤ V.1,
      (X.presheaf.map (homOfLE hW).op).hom s = (X.presheaf.map (homOfLE hW).op).hom t) : s = t :=
  sections_ext_of_locally_eq s t fun x hx => by
    obtain ⟨W, hBW, hxW, hWV⟩ := hB V x hx
    exact ⟨W.1, hWV, hxW, h W hBW hWV⟩

theorem exists_section_glue_der_of_affineBasis {B : X.affineOpens → Prop}
    (hB : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 → ∃ W : X.affineOpens, B W ∧ x ∈ W.1 ∧ W.1 ≤ V.1)
    (δ : ∀ W : X.affineOpens, B W → Γ(X, W.1) → Γ(X, W.1))
    (hc : ∀ (W₁ W₂ : X.affineOpens) (h₁ : B W₁) (h₂ : B W₂) (h : W₂.1 ≤ W₁.1) (a : Γ(X, W₁.1)),
      δ W₂ h₂ ((X.presheaf.map (homOfLE h).op).hom a) =
        (X.presheaf.map (homOfLE h).op).hom (δ W₁ h₁ a))
    (V : X.affineOpens) (a : Γ(X, V.1)) :
    ∃ s : Γ(X, V.1), ∀ (W : X.affineOpens) (hW : B W) (hWV : W.1 ≤ V.1),
      (X.presheaf.map (homOfLE hWV).op).hom s = δ W hW ((X.presheaf.map (homOfLE hWV).op).hom a) := by
  obtain ⟨s, hs⟩ := exists_section_glue_of_cover (V := V.1) (ι := {W : X.affineOpens // B W ∧ W.1 ≤ V.1})
    (fun i => i.1.1) (fun i => i.2.2)
    (fun x hx => by
      obtain ⟨W, hBW, hxW, hWV⟩ := hB V x hx
      exact ⟨⟨W, hBW, hWV⟩, hxW⟩)
    (fun i => δ i.1 i.2.1 ((X.presheaf.map (homOfLE i.2.2).op).hom a)) (by
      intro i j x hx
      obtain ⟨V', hxV', hV'⟩ := exists_affineOpen_mem_le hx
      obtain ⟨W, hBW, hxW, hWV'⟩ := hB V' x hxV'
      have hi : W.1 ≤ i.1.1 := hWV'.trans (hV'.trans inf_le_left)
      have hj : W.1 ≤ j.1.1 := hWV'.trans (hV'.trans inf_le_right)
      refine ⟨W.1, hi, hj, hxW, ?_⟩
      rw [← hc i.1 W i.2.1 hBW hi, ← hc j.1 W j.2.1 hBW hj, presheafMap_presheafMap_homOfLE, presheafMap_presheafMap_homOfLE])
  exact ⟨s, fun W hW hWV => hs ⟨W, hW, hWV⟩⟩

end Glue

theorem existsUniqueDerGlueOfAffineBasis : ExistsUniqueDerGlueOfAffineBasis.{u} := by
  intro k _ X p B hB δ hδ hc
  have hδ' : ∀ W hW, IsElementaryDerivation (Hironaka.sectionsAlgebraMap k p W.1) (δ W hW) :=
    fun W hW => (derivation_exists_iff_isElementaryDerivation _ _).mp (hδ W hW)
  choose g hg using exists_section_glue_der_of_affineBasis hB δ hc
  have char : ∀ (V : X.affineOpens) (a s : Γ(X, V.1)),
      (∀ (W : X.affineOpens) (hW : B W) (hWV : W.1 ≤ V.1),
        (X.presheaf.map (homOfLE hWV).op).hom s = δ W hW ((X.presheaf.map (homOfLE hWV).op).hom a)) →
      s = g V a :=
    fun V a s hs => sections_ext_of_affineBasis hB V _ _ fun W hW hWV => (hs W hW hWV).trans (hg V a W hW hWV).symm
  refine ⟨⟨g, ?_, ?_⟩, ?_, ?_⟩
  · intro V
    apply (derivation_exists_iff_isElementaryDerivation _ _).mpr
    refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
    · symm; apply char; intro W hW hWV
      rw [map_add, hg, hg, map_add, (hδ' W hW).1]
    · symm; apply char; intro W hW hWV
      simp only [map_add, map_mul]
      rw [hg, hg, (hδ' W hW).2.1]
    · symm; apply char; intro W hW hWV
      rw [map_zero, Hironaka.sectionsAlgebraMap_restrict_apply, (hδ' W hW).2.2]
  · intro V V' h a
    symm; apply char; intro W hW hWV
    rw [presheafMap_presheafMap_homOfLE, presheafMap_presheafMap_homOfLE]
    exact hg V a W hW _
  · intro W hW
    funext a
    symm; apply char; intro W' hW' hW'W
    exact (hc W W' hW hW' hW'W a).symm
  · intro θ hθ
    apply SchemeDerivation.ext_of_der_eq
    intro V a
    apply char
    intro W hW hWV
    rw [← θ.map_restrict, hθ W hW]

theorem existsUniqueDerExtOfAffine : ExistsUniqueDerExtOfAffine.{u} := by
  intro k _ X _ p D hD
  have hB : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 →
      ∃ W : X.affineOpens, (fun W : X.affineOpens => ∃ f : Γ(X, ⊤), W.1 = X.basicOpen f) W ∧
        x ∈ W.1 ∧ W.1 ≤ V.1 := by
    intro V x hx
    obtain ⟨f, hfV, hxf⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x, hx⟩ trivial
    exact ⟨⟨X.basicOpen f, (isAffineOpen_top X).basicOpen f⟩, ⟨f, rfl⟩, hxf, hfV⟩
  have key : ∀ W : X.affineOpens, (∃ f : Γ(X, ⊤), W.1 = X.basicOpen f) →
      ∃ d : Γ(X, W.1) → Γ(X, W.1), IsElementaryDerivation (Hironaka.sectionsAlgebraMap k p W.1) d ∧
        ∀ s : Γ(X, ⊤), d ((X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom s) =
          (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom (D s) := by
    rintro W ⟨f, hf⟩
    letI : Algebra Γ(X, ⊤) Γ(X, W.1) := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom.toAlgebra
    haveI : IsLocalization.Away f Γ(X, W.1) :=
      (isAffineOpen_top X).isLocalization_of_eq_basicOpen f (homOfLE le_top) hf
    letI : Algebra k Γ(X, ⊤) := Hironaka.sectionsAlgebra k p ⊤
    letI : Algebra k Γ(X, W.1) := Hironaka.sectionsAlgebra k p W.1
    haveI : IsScalarTower k Γ(X, ⊤) Γ(X, W.1) := IsScalarTower.of_algebraMap_eq
      (fun c => (Hironaka.sectionsAlgebraMap_restrict_apply k p le_top c).symm)
    obtain ⟨D', hD'⟩ := hD
    refine ⟨D'.localizationMap (S' := Γ(X, W.1)) (Submonoid.powers f),
      (derivation_exists_iff_isElementaryDerivation _ _).mp ⟨_, rfl⟩, fun s => ?_⟩
    have := Derivation.localizationMap_algebraMap (S' := Γ(X, W.1)) D' (Submonoid.powers f) s
    rw [hD'] at this
    exact this
  choose δ hδ hδres using key
  have uniq : ∀ (W : X.affineOpens) (hW : ∃ f : Γ(X, ⊤), W.1 = X.basicOpen f)
      (d : Γ(X, W.1) → Γ(X, W.1)), (∀ x y, d (x * y) = x * d y + y * d x) →
      (∀ s, d ((X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom s) =
        (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom (D s)) → ∀ z, d z = δ W hW z := by
    intro W hW d hd hds z
    obtain ⟨f, hf⟩ := id hW
    letI : Algebra Γ(X, ⊤) Γ(X, W.1) := (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom.toAlgebra
    haveI : IsLocalization.Away f Γ(X, W.1) :=
      (isAffineOpen_top X).isLocalization_of_eq_basicOpen f (homOfLE le_top) hf
    refine der_ext_of_localization (X.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom (RingHom.id _)
      (Submonoid.powers f) ?_ ?_ d (δ W hW) hd (hδ W hW).2.1 ?_ z
    · intro z
      obtain ⟨⟨a, m⟩, hz⟩ := IsLocalization.surj (Submonoid.powers f) z
      exact ⟨a, m, m.2, hz⟩
    · intro m hm
      exact IsLocalization.map_units Γ(X, W.1) (⟨m, hm⟩ : Submonoid.powers f)
    · intro s
      rw [hds, hδres]
  have hc : ∀ (W₁ W₂ : X.affineOpens) (h₁ : ∃ f : Γ(X, ⊤), W₁.1 = X.basicOpen f)
      (h₂ : ∃ f : Γ(X, ⊤), W₂.1 = X.basicOpen f) (h : W₂.1 ≤ W₁.1) (a : Γ(X, W₁.1)),
      δ W₂ h₂ ((X.presheaf.map (homOfLE h).op).hom a) =
        (X.presheaf.map (homOfLE h).op).hom (δ W₁ h₁ a) := by
    intro W₁ W₂ h₁ h₂ h a
    obtain ⟨f, hf⟩ := id h₁
    letI : Algebra Γ(X, ⊤) Γ(X, W₁.1) :=
      (X.presheaf.map (homOfLE (le_top : W₁.1 ≤ ⊤)).op).hom.toAlgebra
    haveI : IsLocalization.Away f Γ(X, W₁.1) :=
      (isAffineOpen_top X).isLocalization_of_eq_basicOpen f (homOfLE le_top) hf
    refine der_ext_of_localization (X.presheaf.map (homOfLE (le_top : W₁.1 ≤ ⊤)).op).hom
      (X.presheaf.map (homOfLE h).op).hom (Submonoid.powers f) ?_ ?_
      (fun a => δ W₂ h₂ ((X.presheaf.map (homOfLE h).op).hom a))
      (fun a => (X.presheaf.map (homOfLE h).op).hom (δ W₁ h₁ a)) ?_ ?_ ?_ a
    · intro z
      obtain ⟨⟨a, m⟩, hz⟩ := IsLocalization.surj (Submonoid.powers f) z
      exact ⟨a, m, m.2, hz⟩
    · intro m hm
      exact IsLocalization.map_units Γ(X, W₁.1) (⟨m, hm⟩ : Submonoid.powers f)
    · intro x y
      simp only [map_mul]
      rw [(hδ W₂ h₂).2.1]
    · intro x y
      rw [(hδ W₁ h₁).2.1, map_add, map_mul, map_mul]
    · intro s
      rw [presheafMap_presheafMap_homOfLE, hδres, hδres, presheafMap_presheafMap_homOfLE]
  obtain ⟨θ, hθ, huniq⟩ := existsUniqueDerGlueOfAffineBasis k X p (fun W : X.affineOpens => ∃ f : Γ(X, ⊤), W.1 = X.basicOpen f)
    hB δ (fun W hW => (derivation_exists_iff_isElementaryDerivation _ _).mpr (hδ W hW)) hc
  refine ⟨θ, ?_, ?_⟩
  · funext a
    apply sections_ext_of_affineBasis hB ⟨⊤, isAffineOpen_top X⟩
    intro W hW hWV
    rw [← θ.map_restrict, hθ W hW]
    exact hδres W hW a
  · intro θ' hθ'
    apply huniq
    intro W hW
    funext z
    apply uniq W hW _ (fun x y => (θ'.isElementaryDerivation_der W).2.1 x y)
    intro s
    rw [θ'.map_restrict ⟨⊤, isAffineOpen_top X⟩ W le_top, hθ']

section OpenImm

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  (f : Y ⟶ X) [IsOpenImmersion f] (θ : SchemeDerivation k X p)

abbrev imageAffineOpen (V : Y.affineOpens) : X.affineOpens := ⟨f ''ᵁ V.1, V.2.image_of_isOpenImmersion f⟩

theorem image_le_of_le_preimage {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) : f ''ᵁ V ≤ U :=
  (f.image_mono h).trans (f.image_preimage_le U)

theorem appLE_eq_presheafMap_comp_appIso {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V h = X.presheaf.map (homOfLE (image_le_of_le_preimage f h)).op ≫ (f.appIso V).hom := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]

noncomputable def openImmersionLiftDer (V : Y.affineOpens) (b : Γ(Y, V.1)) : Γ(Y, V.1) :=
  (f.appIso V.1).hom.hom (θ.der (imageAffineOpen f V) ((f.appIso V.1).inv.hom b))

theorem openImmersionLiftDer_appLE (U : X.affineOpens) (V : Y.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1) (a : Γ(X, U.1)) :
    openImmersionLiftDer f θ V ((f.appLE U.1 V.1 h).hom a) = (f.appLE U.1 V.1 h).hom (θ.der U a) := by
  unfold openImmersionLiftDer
  rw [appLE_eq_presheafMap_comp_appIso f h, CommRingCat.comp_apply, CommRingCat.comp_apply, commRingCatIso_inv_hom_apply]
  erw [θ.map_restrict U (imageAffineOpen f V) (image_le_of_le_preimage f h) a]

theorem openImmersionLiftDer_isElementaryDerivation (V : Y.affineOpens) :
    IsElementaryDerivation (Hironaka.sectionsAlgebraMap k (f ≫ p) V.1) (openImmersionLiftDer f θ V) := by
  have h1 : ∀ a b : Γ(X, f ''ᵁ V.1), θ.der (imageAffineOpen f V) (a + b) = θ.der (imageAffineOpen f V) a + θ.der (imageAffineOpen f V) b :=
    (θ.isElementaryDerivation_der (imageAffineOpen f V)).1
  have h2 : ∀ a b : Γ(X, f ''ᵁ V.1),
      θ.der (imageAffineOpen f V) (a * b) = a * θ.der (imageAffineOpen f V) b + b * θ.der (imageAffineOpen f V) a :=
    (θ.isElementaryDerivation_der (imageAffineOpen f V)).2.1
  have h3 := (θ.isElementaryDerivation_der (imageAffineOpen f V)).2.2
  refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
  · simp only [openImmersionLiftDer, map_add, h1]
  · simp only [openImmersionLiftDer, map_mul, h2, map_add, commRingCatIso_hom_inv_apply]
  · have e : Hironaka.sectionsAlgebraMap k (f ≫ p) V.1 c =
        (f.appIso V.1).hom.hom (Hironaka.sectionsAlgebraMap k p (f ''ᵁ V.1) c) := by
      rw [← appLE_sectionsAlgebraMap k p f (f.preimage_image_eq V.1).ge, Scheme.Hom.appIso_hom']
    simp only [openImmersionLiftDer, e, commRingCatIso_inv_hom_apply]
    erw [h3]
    exact map_zero _

noncomputable def openImmersionLift : SchemeDerivation k Y (f ≫ p) where
  der := openImmersionLiftDer f θ
  isDerivation V := (derivation_exists_iff_isElementaryDerivation _ _).mpr (openImmersionLiftDer_isElementaryDerivation f θ V)
  map_restrict V V' h b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = (f.appLE (imageAffineOpen f V).1 V.1 (f.preimage_image_eq V.1).ge).hom c :=
      ⟨(f.appIso V.1).inv.hom b, by
        show b = (f.appLE (f ''ᵁ V.1) V.1 (f.preimage_image_eq V.1).ge).hom _
        rw [← Scheme.Hom.appIso_hom', commRingCatIso_hom_inv_apply]⟩
    rw [presheafMap_appLE, openImmersionLiftDer_appLE f θ (imageAffineOpen f V) V', openImmersionLiftDer_appLE f θ (imageAffineOpen f V) V, presheafMap_appLE]

theorem openImmersionLift_isLift : (openImmersionLift f θ).IsLift f θ := fun U V h a => openImmersionLiftDer_appLE f θ U V h a

theorem eq_openImmersionLift (θ' : SchemeDerivation k Y (f ≫ p)) (h : θ'.IsLift f θ) : θ' = openImmersionLift f θ := by
  apply SchemeDerivation.ext_of_der_eq
  intro V b
  obtain ⟨c, rfl⟩ : ∃ c, b = (f.appLE (imageAffineOpen f V).1 V.1 (f.preimage_image_eq V.1).ge).hom c :=
    ⟨(f.appIso V.1).inv.hom b, by
      show b = (f.appLE (f ''ᵁ V.1) V.1 (f.preimage_image_eq V.1).ge).hom _
      rw [← Scheme.Hom.appIso_hom', commRingCatIso_hom_inv_apply]⟩
  exact (h (imageAffineOpen f V) V _ c).trans (openImmersionLiftDer_appLE f θ (imageAffineOpen f V) V _ c).symm

end OpenImm

theorem existsUniqueLiftOpenImmersion : ExistsUniqueLiftOpenImmersion.{u} := by
  intro k _ X Y p f _ θ
  exact ⟨openImmersionLift f θ, openImmersionLift_isLift f θ, fun θ' h => eq_openImmersionLift f θ θ' h⟩

theorem derivationLiftComp : DerivationLiftComp.{u} := by
  intro k _ X Y Z p q r f g θX θY θZ hY hZ U W h a
  apply sections_ext_of_locally_eq
  intro z hz
  have hgz : g.base z ∈ f ⁻¹ᵁ U.1 := h hz
  obtain ⟨V, hzV, hV⟩ := exists_affineOpen_mem_le hgz
  obtain ⟨W', hzW', hW'⟩ := exists_affineOpen_mem_le (show z ∈ W.1 ⊓ g ⁻¹ᵁ V.1 from ⟨hz, hzV⟩)
  refine ⟨W'.1, hW'.trans inf_le_left, hzW', ?_⟩
  rw [← θZ.map_restrict W W' (hW'.trans inf_le_left), presheafMap_appLE, presheafMap_appLE,
    ← Scheme.Hom.appLE_comp_appLE g f U.1 V.1 W'.1 hV (hW'.trans inf_le_right),
    CommRingCat.comp_apply, CommRingCat.comp_apply, hZ V W', hY U V]

theorem preservesComapOfLift : PreservesComapOfLift.{u} := by
  intro k _ X Y p q f θX θY I hlift hpres V b hb
  apply mem_idealSheafData_ideal_of_locally_mem
  intro y hy
  obtain ⟨U, hyU, -⟩ := exists_affineOpen_mem_le (show f.base y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨W, hyW, hW⟩ := exists_affineOpen_mem_le (show y ∈ V.1 ⊓ f ⁻¹ᵁ U.1 from ⟨hy, hyU⟩)
  refine ⟨W, hW.trans inf_le_left, hyW, ?_⟩
  have e : W.1 ≤ f ⁻¹ᵁ U.1 := hW.trans inf_le_right
  rw [← θY.map_restrict V W _]
  have hres : (Y.presheaf.map (homOfLE (hW.trans inf_le_left)).op).hom b ∈ (I.comap f).ideal W :=
    (I.comap f).ideal_le_comap_ideal (show W ≤ V from hW.trans inf_le_left) hb
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f U W e] at hres ⊢
  exact der_mem_ideal_map_of_lift _ _ (θX.der U) (θY.der W) (θY.isElementaryDerivation_der W).1 (θY.isElementaryDerivation_der W).2.1 (fun a => hlift U W e a)
    (hpres U) _ hres

theorem preservesIffOpenCover : PreservesIffOpenCover.{u} := by
  intro k _ X p θ I ι U hU θU hθU
  constructor
  · intro h i
    exact preservesComapOfLift k X (U i).toScheme p ((U i).ι ≫ p) (U i).ι θ (θU i) I (hθU i) h
  · intro h V a ha
    have hpres : ∀ i (V' : (U i).toScheme.affineOpens) (b : Γ(X, (imageAffineOpen (U i).ι V').1)),
        b ∈ I.ideal (imageAffineOpen (U i).ι V') → θ.der (imageAffineOpen (U i).ι V') b ∈ I.ideal (imageAffineOpen (U i).ι V') := by
      intro i V' b hb
      have e := eq_openImmersionLift (U i).ι θ (θU i) (hθU i)
      have h1 : ((U i).ι.appIso V'.1).hom.hom b ∈ (I.comap (U i).ι).ideal V' := by
        rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap, commRingCatIso_inv_hom_apply]
        exact hb
      have h2 := h i V' _ h1
      have h3 : (θU i).der V' (((U i).ι.appIso V'.1).hom.hom b) =
          ((U i).ι.appIso V'.1).hom.hom (θ.der (imageAffineOpen (U i).ι V') b) := by
        rw [e]
        show openImmersionLiftDer _ θ V' _ = _
        unfold openImmersionLiftDer
        rw [commRingCatIso_inv_hom_apply]
      rw [h3, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap, commRingCatIso_inv_hom_apply] at h2
      exact h2
    apply mem_idealSheafData_ideal_of_locally_mem
    intro x hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ ⨆ i, U i by rw [hU]; trivial)
    have hxr : x ∈ (U i).ι.opensRange := by rwa [Scheme.Opens.opensRange_ι]
    obtain ⟨x', rfl⟩ := hxr
    obtain ⟨V', hxV', hV'⟩ := exists_affineOpen_mem_le (show x' ∈ (U i).ι ⁻¹ᵁ V.1 from hx)
    refine ⟨imageAffineOpen (U i).ι V', image_le_of_le_preimage _ hV', ⟨x', hxV', rfl⟩, ?_⟩
    rw [← θ.map_restrict V (imageAffineOpen (U i).ι V') (image_le_of_le_preimage _ hV') a]
    exact hpres i V' _ (I.ideal_le_comap_ideal (show imageAffineOpen (U i).ι V' ≤ V from image_le_of_le_preimage _ hV') ha)

end Foliation.EquivariantResolution
