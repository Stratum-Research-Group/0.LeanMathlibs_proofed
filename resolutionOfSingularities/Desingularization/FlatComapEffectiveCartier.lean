import Desingularization.Statements

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Desingularization.ResidueCharZero

variable {X Y : Scheme.{u}}

theorem ideal_comap_eq_ker_app (I : Y.IdealSheafData) (φ : X ⟶ Y) (V : X.affineOpens) :
    (I.comap φ).ideal V = RingHom.ker ((pullback.fst φ I.subschemeι).app V).hom := by
  change (pullback.fst φ I.subschemeι).ker.ideal V = _
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
  exact (RingHom.ker_eq_comap_bot _).symm

theorem appLE_eq_of_eq {Z W : Scheme.{u}} {g₁ g₂ : Z ⟶ W} (h : g₁ = g₂) (U : W.Opens) (V : Z.Opens)
    (e₁ : V ≤ g₁ ⁻¹ᵁ U) (e₂ : V ≤ g₂ ⁻¹ᵁ U) : g₁.appLE U V e₁ = g₂.appLE U V e₂ := by
  subst h
  rfl

theorem app_comp_appLE_of_comp_eq {P : Scheme.{u}} (p : P ⟶ X) (V : X.Opens) (hV : IsAffineOpen V)
    (C : CommRingCat.{u}) (q : Γ(X, V) ⟶ C) (g : Spec C ⟶ P) (hg : g ≫ p = Spec.map q ≫ hV.fromSpec)
    (htop : (⊤ : (Spec C).Opens) ≤ g ⁻¹ᵁ (p ⁻¹ᵁ V)) :
    p.app V ≫ g.appLE _ ⊤ htop = q ≫ (Scheme.ΓSpecIso C).inv := by
  have e₁ : (⊤ : (Spec Γ(X, V)).Opens) ≤ hV.fromSpec ⁻¹ᵁ V := hV.fromSpec_preimage_self.ge
  have e₂ : (⊤ : (Spec C).Opens) ≤ Spec.map q ⁻¹ᵁ ⊤ := le_top
  rw [← Scheme.Hom.appLE_eq_app p, Scheme.Hom.appLE_comp_appLE,
    appLE_eq_of_eq hg _ _ _ (le_trans e₂ (Scheme.Hom.preimage_mono _ e₁)),
    ← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ e₁ e₂]
  simp only [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp, ← op_comp]
  rw [Scheme.ΓSpecIso_inv_naturality]
  congr 1

theorem map_appLE_le_ideal_comap (I : Y.IdealSheafData) (φ : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ φ ⁻¹ᵁ (U : Y.Opens)) :
    (I.ideal U).map (φ.appLE U V e).hom ≤ (I.comap φ).ideal V := by
  rw [ideal_comap_eq_ker_app, Ideal.map_le_iff_le_comap]
  intro a ha
  have hle : pullback.fst φ I.subschemeι ⁻¹ᵁ (V : X.Opens) ≤
      pullback.snd φ I.subschemeι ⁻¹ᵁ (I.subschemeι ⁻¹ᵁ (U : Y.Opens)) := by
    intro z hz
    have h1 : (pullback.fst φ I.subschemeι ≫ φ).base z ∈ (U : Y.Opens) := e hz
    rw [pullback.condition] at h1
    exact h1
  have key : φ.appLE U V e ≫ (pullback.fst φ I.subschemeι).app V =
      I.subschemeι.app U ≫ (pullback.snd φ I.subschemeι).appLE _ _ hle := by
    rw [← Scheme.Hom.appLE_eq_app (pullback.fst φ I.subschemeι), ← Scheme.Hom.appLE_eq_app I.subschemeι,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_eq_of_eq pullback.condition _ _ _ _
  have h0 : (I.subschemeι.app U).hom a = 0 := by
    rw [← RingHom.mem_ker, I.ker_subschemeι_app U]
    exact ha
  rw [Ideal.mem_comap, RingHom.mem_ker, ← CommRingCat.comp_apply, key, CommRingCat.comp_apply, h0, map_zero]

theorem ker_app_fst_le_ker (I : Y.IdealSheafData) (φ : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ φ ⁻¹ᵁ (U : Y.Opens)) (C : CommRingCat.{u}) (q : Γ(X, V) ⟶ C)
    (hq : ∀ a ∈ I.ideal U, q.hom ((φ.appLE U V e).hom a) = 0) :
    RingHom.ker ((pullback.fst φ I.subschemeι).app V).hom ≤ RingHom.ker q.hom := by
  let ψ : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ (U : Y.Opens)) ⟶ C :=
    (I.subschemeObjIso U).hom ≫ CommRingCat.ofHom (Ideal.Quotient.lift (I.ideal U)
      (q.hom.comp (φ.appLE U V e).hom) hq)
  have hψ : I.subschemeι.app U ≫ ψ = φ.appLE U V e ≫ q := by
    rw [I.subschemeι_app, Category.assoc, Iso.inv_hom_id_assoc]
    ext a
    rfl
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have hV : IsAffineOpen (V : X.Opens) := V.2
  have hU' : IsAffineOpen (I.subschemeι ⁻¹ᵁ (U : Y.Opens)) := hU.preimage _
  have hsq : (Spec.map q ≫ hV.fromSpec) ≫ φ = (Spec.map ψ ≫ hU'.fromSpec) ≫ I.subschemeι := by
    rw [Category.assoc, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec φ hU hV e,
      ← IsAffineOpen.SpecMap_appLE_fromSpec I.subschemeι hU hU' le_rfl, ← Category.assoc,
      ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, Scheme.Hom.appLE_eq_app, hψ]
  obtain ⟨g, hg⟩ : ∃ g : Spec C ⟶ pullback φ I.subschemeι,
      g ≫ pullback.fst φ I.subschemeι = Spec.map q ≫ hV.fromSpec :=
    ⟨pullback.lift _ _ hsq, pullback.lift_fst _ _ _⟩
  have htop : (⊤ : (Spec C).Opens) ≤ g ⁻¹ᵁ (pullback.fst φ I.subschemeι ⁻¹ᵁ (V : X.Opens)) := by
    intro z _
    change (g ≫ pullback.fst φ I.subschemeι).base z ∈ (V : X.Opens)
    rw [hg]
    change hV.fromSpec.base ((Spec.map q).base z) ∈ (V : X.Opens)
    have hr : Set.range hV.fromSpec.base = (V : Set X) := hV.range_fromSpec
    exact hr.subset ⟨_, rfl⟩
  have hcomp : (pullback.fst φ I.subschemeι).app (V : X.Opens) ≫ g.appLE _ ⊤ htop =
      q ≫ (Scheme.ΓSpecIso C).inv :=
    app_comp_appLE_of_comp_eq (pullback.fst φ I.subschemeι) (V : X.Opens) hV C q g hg htop
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  have h1 : ((Scheme.ΓSpecIso C).inv).hom (q.hom a) = 0 := by
    rw [← CommRingCat.comp_apply, ← hcomp, CommRingCat.comp_apply, ha, map_zero]
  have h2 := congrArg (Scheme.ΓSpecIso C).hom.hom h1
  rwa [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, map_zero] at h2

theorem ideal_comap_le_map_appLE (I : Y.IdealSheafData) (φ : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ φ ⁻¹ᵁ (U : Y.Opens)) :
    (I.comap φ).ideal V ≤ (I.ideal U).map (φ.appLE U V e).hom := by
  rw [ideal_comap_eq_ker_app]
  intro a ha
  have h := ker_app_fst_le_ker I φ U V e (CommRingCat.of (Γ(X, V) ⧸ (I.ideal U).map (φ.appLE U V e).hom))
    (CommRingCat.ofHom (Ideal.Quotient.mk _))
    (fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hb)) ha
  rw [RingHom.mem_ker] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

theorem ideal_comap_eq_map_appLE (I : Y.IdealSheafData) (φ : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ φ ⁻¹ᵁ (U : Y.Opens)) :
    (I.comap φ).ideal V = (I.ideal U).map (φ.appLE U V e).hom :=
  le_antisymm (ideal_comap_le_map_appLE I φ U V e) (map_appLE_le_ideal_comap I φ U V e)

theorem mem_nonZeroDivisors_map_of_flat {A B : Type u} [CommRing A] [CommRing B] (ρ : A →+* B)
    (hρ : ρ.Flat) {a : A} (ha : a ∈ nonZeroDivisors A) : ρ a ∈ nonZeroDivisors B := by
  let := ρ.toAlgebra
  have : Module.Flat A B := hρ
  have hreg : IsSMulRegular B a := Module.Flat.isSMulRegular_of_nonZeroDivisors ha
  have hr : ∀ b : B, ρ a * b = 0 → b = 0 := by
    intro b hb
    apply hreg
    change ρ a * b = ρ a * 0
    rw [hb, mul_zero]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨hr, fun b hb => hr b (by rw [mul_comm]; exact hb)⟩

theorem isEffectiveCartier_comap_of_flat {I : Y.IdealSheafData} (hI : IsEffectiveCartier I) (φ : X ⟶ Y)
    [Flat φ] : IsEffectiveCartier (I.comap φ) := by
  intro x
  obtain ⟨U, f, hxU, hf, hIU⟩ := hI (φ.base x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ ((φ ⁻¹ᵁ (U : Y.Opens) : X.Opens) : Set X) from hxU)
      (φ ⁻¹ᵁ (U : Y.Opens)).2
  have e : V ≤ φ ⁻¹ᵁ (U : Y.Opens) := hVU
  refine ⟨⟨V, hV⟩, (φ.appLE U V e).hom f, hxV,
    mem_nonZeroDivisors_map_of_flat _ (φ.flat_appLE U.2 hV e) hf, ?_⟩
  rw [ideal_comap_eq_map_appLE I φ U ⟨V, hV⟩ e, hIU, Ideal.map_span, Set.image_singleton]

end Desingularization.ResidueCharZero
