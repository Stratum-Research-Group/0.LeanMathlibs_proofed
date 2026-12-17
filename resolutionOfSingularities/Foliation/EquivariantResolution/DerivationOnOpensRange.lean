import Mathlib
import Foliation.EquivariantResolution.DerivationSheaf

universe u

open AlgebraicGeometry CategoryTheory Opposite

set_option linter.style.haveILetI false

namespace Foliation.EquivariantResolution

open Statement

theorem IsElementaryDerivation.map_sub {k : Type u} [CommRing k] {A : Type u} [CommRing A] {φ : k →+* A} {d : A → A}
    (h : IsElementaryDerivation φ d) (x y : A) : d (x - y) = d x - d y := by
  have := h.1 (x - y) y
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem appLE_presheafMap_homOfLE {X Y : Scheme.{u}} (f : Y ⟶ X) {U U' : X.Opens} {V : Y.Opens} (h : U' ≤ U)
    (e : V ≤ f ⁻¹ᵁ U') (x : Γ(X, U)) :
    (f.appLE U' V e).hom ((X.presheaf.map (homOfLE h).op).hom x) =
      (f.appLE U V (e.trans fun _ hy => h hy)).hom x := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

theorem exists_der_quotient_of_surjective {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hs : Function.Surjective φ)
    (dA : A → A) (hadd : ∀ x y, dA (x + y) = dA x + dA y) (hmul : ∀ x y, dA (x * y) = x * dA y + y * dA x)
    (hker : ∀ a, φ a = 0 → φ (dA a) = 0) :
    (∀ a, φ (dA (Function.surjInv hs (φ a))) = φ (dA a)) ∧
    (∀ b c, φ (dA (Function.surjInv hs (b + c))) =
      φ (dA (Function.surjInv hs b)) + φ (dA (Function.surjInv hs c))) ∧
    (∀ b c, φ (dA (Function.surjInv hs (b * c))) =
      b * φ (dA (Function.surjInv hs c)) + c * φ (dA (Function.surjInv hs b))) := by
  have hsub : ∀ x y, dA (x - y) = dA x - dA y := by
    intro x y
    have := hadd (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have spec : ∀ a, φ (dA (Function.surjInv hs (φ a))) = φ (dA a) := by
    intro a
    have h0 : φ (Function.surjInv hs (φ a) - a) = 0 := by
      rw [map_sub, Function.surjInv_eq hs, sub_self]
    have := hker _ h0
    rw [hsub, map_sub, sub_eq_zero] at this
    exact this
  refine ⟨spec, fun b c => ?_, fun b c => ?_⟩
  · obtain ⟨a, rfl⟩ := hs b
    obtain ⟨a', rfl⟩ := hs c
    rw [← map_add, spec, spec, spec, hadd, map_add]
  · obtain ⟨a, rfl⟩ := hs b
    obtain ⟨a', rfl⟩ := hs c
    rw [← map_mul, spec, spec, spec, hmul, map_add, map_mul, map_mul]

theorem existsUnique_lift_of_affineBasis {k : Type u} [Field k] {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {q : Y ⟶ Spec (CommRingCat.of k)} (f : Y ⟶ X) (θ : SchemeDerivation k X p)
    (B : Y.affineOpens → Prop)
    (hB : ∀ (V : Y.affineOpens) (y : Y), y ∈ V.1 → ∃ W : Y.affineOpens, B W ∧ y ∈ W.1 ∧ W.1 ≤ V.1)
    (δ : ∀ W : Y.affineOpens, B W → Γ(Y, W.1) → Γ(Y, W.1))
    (hδ : ∀ W hW, IsElementaryDerivation (Hironaka.sectionsAlgebraMap k q W.1) (δ W hW))
    (hP : ∀ W hW (U : X.affineOpens) (e : W.1 ≤ f ⁻¹ᵁ U.1) (a : Γ(X, U.1)),
      δ W hW ((f.appLE U.1 W.1 e).hom a) = (f.appLE U.1 W.1 e).hom (θ.der U a))
    (hS : ∀ W (hW : B W), ∃ (U : X.affineOpens) (e : W.1 ≤ f ⁻¹ᵁ U.1),
      Function.Surjective (f.appLE U.1 W.1 e).hom) :
    ∃! θY : SchemeDerivation k Y q, θY.IsLift f θ := by
  have hc : ∀ (W₁ W₂ : Y.affineOpens) (h₁ : B W₁) (h₂ : B W₂) (h : W₂.1 ≤ W₁.1) (b : Γ(Y, W₁.1)),
      δ W₂ h₂ ((Y.presheaf.map (homOfLE h).op).hom b) =
        (Y.presheaf.map (homOfLE h).op).hom (δ W₁ h₁ b) := by
    intro W₁ W₂ h₁ h₂ h b
    obtain ⟨U, e, hs⟩ := hS W₁ h₁
    obtain ⟨a, rfl⟩ := hs b
    rw [hP W₁ h₁ U e a, presheafMap_appLE, presheafMap_appLE, hP W₂ h₂ U (h.trans e) a]
  obtain ⟨θY, hθY, huniq⟩ := existsUniqueDerGlueOfAffineBasis k Y q B hB δ (fun W hW => (derivation_exists_iff_isElementaryDerivation _ _).mpr (hδ W hW)) hc
  have hlift : θY.IsLift f θ := by
    intro U V e a
    apply sections_ext_of_affineBasis hB V
    intro W hW hWV
    rw [← θY.map_restrict V W hWV, presheafMap_appLE, presheafMap_appLE, hθY W hW, hP W hW U (hWV.trans e) a]
  refine ⟨θY, hlift, fun θ' h' => huniq θ' fun W hW => ?_⟩
  funext b
  obtain ⟨U, e, hs⟩ := hS W hW
  obtain ⟨a, rfl⟩ := hs b
  rw [h' U W e a, hP W hW U e a]

theorem subschemeι_appLE_surjective_and_ker {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (V : I.subscheme.Opens)
    (hV : V = I.subschemeι ⁻¹ᵁ U.1) (e : V ≤ I.subschemeι ⁻¹ᵁ U.1) :
    Function.Surjective (I.subschemeι.appLE U.1 V e).hom ∧
      RingHom.ker (I.subschemeι.appLE U.1 V e).hom = I.ideal U := by
  subst hV
  rw [Scheme.Hom.appLE_eq_app]
  exact ⟨I.subschemeι_app_surjective U, I.ker_subschemeι_app U⟩

theorem exists_appLE_bijective_image_of_isOpenImmersion_comp {X Y : Scheme.{u}} (f : Y ⟶ X) (Vy : Y.Opens) [IsOpenImmersion (Vy.ι ≫ f)]
    (W' : Vy.toScheme.affineOpens) :
    ∃ e : Vy.ι ''ᵁ W'.1 ≤ f ⁻¹ᵁ ((Vy.ι ≫ f) ''ᵁ W'.1),
      Function.Bijective (f.appLE ((Vy.ι ≫ f) ''ᵁ W'.1) (Vy.ι ''ᵁ W'.1) e).hom ∧
      ∀ U : X.Opens, Vy.ι ''ᵁ W'.1 ≤ f ⁻¹ᵁ U → (Vy.ι ≫ f) ''ᵁ W'.1 ≤ U := by
  have e : Vy.ι ''ᵁ W'.1 ≤ f ⁻¹ᵁ ((Vy.ι ≫ f) ''ᵁ W'.1) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  refine ⟨e, ?_, ?_⟩
  · have h1 : f.appLE ((Vy.ι ≫ f) ''ᵁ W'.1) (Vy.ι ''ᵁ W'.1) e ≫ (Vy.ι.appIso W'.1).hom =
        ((Vy.ι ≫ f).appIso W'.1).hom := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    have h2 : f.appLE ((Vy.ι ≫ f) ''ᵁ W'.1) (Vy.ι ''ᵁ W'.1) e =
        ((Vy.ι ≫ f).appIso W'.1).hom ≫ (Vy.ι.appIso W'.1).inv := by
      rw [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h2]
    exact (((Vy.ι ≫ f).appIso W'.1) ≪≫ (Vy.ι.appIso W'.1).symm).commRingCatIsoToRingEquiv.bijective
  · rintro U hU _ ⟨w, hw, rfl⟩
    exact hU ⟨w, hw, rfl⟩

section Push

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g]
  {q : Y ⟶ Spec (CommRingCat.of k)} (θY : SchemeDerivation k Y q)

abbrev preimageAffineOpen (W : X.affineOpens) (hW : W.1 ≤ g.opensRange) : Y.affineOpens :=
  ⟨g ⁻¹ᵁ W.1, W.2.preimage_of_isOpenImmersion g hW⟩

theorem appLE_preimage_bijective_of_le_opensRange (W : X.Opens) (hW : W ≤ g.opensRange) :
    Function.Bijective (g.appLE W (g ⁻¹ᵁ W) le_rfl).hom := by
  rw [Scheme.Hom.appLE_eq_app]
  haveI := g.isIso_app W hW
  exact (asIso (g.app W)).commRingCatIsoToRingEquiv.bijective

noncomputable def derOnOpensRange (W : X.affineOpens) (hW : W.1 ≤ g.opensRange) (b : Γ(X, W.1)) : Γ(X, W.1) :=
  (RingEquiv.ofBijective (g.appLE W.1 (g ⁻¹ᵁ W.1) le_rfl).hom (appLE_preimage_bijective_of_le_opensRange g W.1 hW)).symm
    (θY.der (preimageAffineOpen g W hW) ((g.appLE W.1 (g ⁻¹ᵁ W.1) le_rfl).hom b))

theorem appLE_derOnOpensRange (W : X.affineOpens) (hW : W.1 ≤ g.opensRange) (b : Γ(X, W.1)) :
    (g.appLE W.1 (g ⁻¹ᵁ W.1) le_rfl).hom (derOnOpensRange g θY W hW b) =
      θY.der (preimageAffineOpen g W hW) ((g.appLE W.1 (g ⁻¹ᵁ W.1) le_rfl).hom b) := by
  unfold derOnOpensRange
  exact (RingEquiv.ofBijective _ (appLE_preimage_bijective_of_le_opensRange g W.1 hW)).apply_symm_apply _

theorem appLE_derOnOpensRange_of_le_preimage (W : X.affineOpens) (hW : W.1 ≤ g.opensRange) (V : Y.affineOpens) (e : V.1 ≤ g ⁻¹ᵁ W.1)
    (b : Γ(X, W.1)) :
    (g.appLE W.1 V.1 e).hom (derOnOpensRange g θY W hW b) = θY.der V ((g.appLE W.1 V.1 e).hom b) := by
  have r : ∀ x, (g.appLE W.1 V.1 e).hom x =
      (Y.presheaf.map (homOfLE e).op).hom ((g.appLE W.1 (g ⁻¹ᵁ W.1) le_rfl).hom x) :=
    fun x => (presheafMap_appLE g le_rfl e x).symm
  rw [r, r, appLE_derOnOpensRange]
  exact (θY.map_restrict (preimageAffineOpen g W hW) V e _).symm

theorem eq_derOnOpensRange (W : X.affineOpens) (hW : W.1 ≤ g.opensRange) (d : Γ(X, W.1) → Γ(X, W.1))
    (hd : ∀ b, (g.appLE W.1 (g ⁻¹ᵁ W.1) le_rfl).hom (d b) =
      θY.der (preimageAffineOpen g W hW) ((g.appLE W.1 (g ⁻¹ᵁ W.1) le_rfl).hom b)) : d = derOnOpensRange g θY W hW := by
  funext b
  apply (appLE_preimage_bijective_of_le_opensRange g W.1 hW).1
  rw [hd, appLE_derOnOpensRange]

theorem derOnOpensRange_isElementaryDerivation {p : X ⟶ Spec (CommRingCat.of k)} (hq : q = g ≫ p) (W : X.affineOpens)
    (hW : W.1 ≤ g.opensRange) : IsElementaryDerivation (Hironaka.sectionsAlgebraMap k p W.1) (derOnOpensRange g θY W hW) := by
  subst hq
  have inj := (appLE_preimage_bijective_of_le_opensRange g W.1 hW).1
  have h1 : ∀ a b : Γ(Y, g ⁻¹ᵁ W.1), θY.der (preimageAffineOpen g W hW) (a + b) =
      θY.der (preimageAffineOpen g W hW) a + θY.der (preimageAffineOpen g W hW) b := (θY.isElementaryDerivation_der (preimageAffineOpen g W hW)).1
  have h2 : ∀ a b : Γ(Y, g ⁻¹ᵁ W.1), θY.der (preimageAffineOpen g W hW) (a * b) =
      a * θY.der (preimageAffineOpen g W hW) b + b * θY.der (preimageAffineOpen g W hW) a := (θY.isElementaryDerivation_der (preimageAffineOpen g W hW)).2.1
  have h3 := (θY.isElementaryDerivation_der (preimageAffineOpen g W hW)).2.2
  refine ⟨fun a b => inj ?_, fun a b => inj ?_, fun c => inj ?_⟩
  · simp only [appLE_derOnOpensRange, map_add, h1]
  · simp only [appLE_derOnOpensRange, map_mul, h2, map_add]
  · rw [appLE_derOnOpensRange, appLE_sectionsAlgebraMap]
    erw [h3]
    rw [map_zero]

theorem derOnOpensRange_presheafMap (W₁ W₂ : X.affineOpens) (h₁ : W₁.1 ≤ g.opensRange) (h₂ : W₂.1 ≤ g.opensRange)
    (h : W₂.1 ≤ W₁.1) (b : Γ(X, W₁.1)) :
    derOnOpensRange g θY W₂ h₂ ((X.presheaf.map (homOfLE h).op).hom b) =
      (X.presheaf.map (homOfLE h).op).hom (derOnOpensRange g θY W₁ h₁ b) := by
  apply (appLE_preimage_bijective_of_le_opensRange g W₂.1 h₂).1
  rw [appLE_derOnOpensRange, appLE_presheafMap_homOfLE, appLE_presheafMap_homOfLE,
    appLE_derOnOpensRange_of_le_preimage g θY W₁ h₁ (preimageAffineOpen g W₂ h₂) (fun _ hy => h hy)]

theorem isLift_of_der_eq_derOnOpensRange {p : X ⟶ Spec (CommRingCat.of k)} (Θ : SchemeDerivation k X p)
    (h : ∀ (W : X.affineOpens) (hW : W.1 ≤ g.opensRange), Θ.der W = derOnOpensRange g θY W hW) :
    θY.IsLift g Θ := by
  intro U V e a
  apply sections_ext_of_locally_eq
  intro y hy
  have hy' : g.base y ∈ U.1 ⊓ g.opensRange := ⟨e hy, ⟨y, rfl⟩⟩
  obtain ⟨W, hyW, hW⟩ := exists_affineOpen_mem_le hy'
  obtain ⟨V', hyV', hV'⟩ := exists_affineOpen_mem_le (show y ∈ V.1 ⊓ g ⁻¹ᵁ W.1 from ⟨hy, hyW⟩)
  have hWU : W.1 ≤ U.1 := hW.trans inf_le_left
  have e' : V'.1 ≤ g ⁻¹ᵁ W.1 := hV'.trans inf_le_right
  refine ⟨V'.1, hV'.trans inf_le_left, hyV', ?_⟩
  rw [← θY.map_restrict V V' (hV'.trans inf_le_left), presheafMap_appLE, presheafMap_appLE,
    ← appLE_presheafMap_homOfLE g hWU e' a, ← appLE_presheafMap_homOfLE g hWU e' (Θ.der U a),
    ← appLE_derOnOpensRange_of_le_preimage g θY W (hW.trans inf_le_right) V' e', ← Θ.map_restrict U W hWU,
    h W (hW.trans inf_le_right)]

end Push

end Foliation.EquivariantResolution
