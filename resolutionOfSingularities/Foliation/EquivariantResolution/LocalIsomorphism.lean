import Mathlib
import Foliation.Statement.EquivariantResolutionHypothesis

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement

def IsLocalIso {X Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∀ y : Y, ∃ V : Y.Opens, y ∈ V ∧ IsOpenImmersion (V.ι ≫ f)

theorem isLocalIso_of_isPullback {A B C D : Scheme.{u}} {fst : A ⟶ B} {snd : A ⟶ C} {f : B ⟶ D}
    {g : C ⟶ D} (h : IsPullback fst snd f g) (hg : IsLocalIso g) : IsLocalIso fst := by
  intro y
  obtain ⟨V, hyV, hV⟩ := hg (snd.base y)
  refine ⟨snd ⁻¹ᵁ V, hyV, ?_⟩
  have sq := (isPullback_morphismRestrict snd V).flip.paste_horiz h
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip hV

theorem isLocalIso_openImmersion_comp {X Y Y₀ : Scheme.{u}} (e : Y₀ ⟶ Y) [IsOpenImmersion e] {g : Y ⟶ X}
    (hg : IsLocalIso g) : IsLocalIso (e ≫ g) := by
  intro y
  obtain ⟨V, hyV, hV⟩ := hg (e.base y)
  refine ⟨e ⁻¹ᵁ V, hyV, ?_⟩
  have h1 : IsOpenImmersion (e ∣_ V) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_morphismRestrict e V).flip inferInstance
  have : (e ⁻¹ᵁ V).ι ≫ e ≫ g = (e ∣_ V) ≫ (V.ι ≫ g) := by
    rw [← Category.assoc, ← Category.assoc, morphismRestrict_ι]
  rw [this]
  infer_instance

theorem isLocalIso_comp_openImmersion {X X₁ Y : Scheme.{u}} {g : Y ⟶ X} (hg : IsLocalIso g) (e : X ⟶ X₁)
    [IsOpenImmersion e] : IsLocalIso (g ≫ e) := by
  intro y
  obtain ⟨V, hyV, hV⟩ := hg y
  refine ⟨V, hyV, ?_⟩
  rw [← Category.assoc]
  infer_instance

theorem isLocalIso_of_isOpenImmersion {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] : IsLocalIso f := by
  intro y
  exact ⟨⊤, trivial, inferInstance⟩

section Cancel

variable {k : Type u} [Field k]

theorem isLift_cancel_of_isLocalIso {X Y Z : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {r : Z ⟶ Spec (CommRingCat.of k)} (f : Z ⟶ Y) (g : Y ⟶ X) (hg : IsLocalIso g)
    (θX : SchemeDerivation k X p) (θY : SchemeDerivation k Y q) (θZ : SchemeDerivation k Z r)
    (hY : θY.IsLift g θX) (hZ : θZ.IsLift (f ≫ g) θX) : θZ.IsLift f θY := by
  have comp : ∀ {A B C : CommRingCat} (φ : A ⟶ B) (ψ : B ⟶ C) (x : A), (φ ≫ ψ).hom x = ψ.hom (φ.hom x) :=
    fun _ _ _ => rfl
  intro U V hV a
  apply Z.IsSheaf.section_ext
  intro z hz
  have hyU : f.base z ∈ U.1 := hV hz
  obtain ⟨O, hyO, hO⟩ := hg (f.base z)
  let y' : O.toScheme := ⟨f.base z, hyO⟩
  obtain ⟨_, ⟨U', hU', rfl⟩, hyU', hU'U⟩ :=
    O.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (show y' ∈ O.ι ⁻¹ᵁ U.1 from hyU)
      (O.ι ⁻¹ᵁ U.1).2
  let ψ : O.toScheme ⟶ X := O.ι ≫ g
  let U₁ : Y.affineOpens := ⟨O.ι ''ᵁ U', IsAffineOpen.image_of_isOpenImmersion (X := O.toScheme) hU' O.ι⟩
  let W : X.affineOpens := ⟨ψ ''ᵁ U', IsAffineOpen.image_of_isOpenImmersion (X := O.toScheme) hU' ψ⟩
  have hU₁U : U₁.1 ≤ U.1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hU'U hx
  have hyU₁ : f.base z ∈ U₁.1 := ⟨y', hyU', rfl⟩
  have hWU₁ : U₁.1 ≤ g ⁻¹ᵁ W.1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  have hU'₁ : U' ≤ O.ι ⁻¹ᵁ U₁.1 := fun x hx => ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨V₁, hV₁, rfl⟩, hzV₁, hV₁le⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (show z ∈ V.1 ⊓ f ⁻¹ᵁ U₁.1 from ⟨hz, hyU₁⟩)
      (V.1 ⊓ f ⁻¹ᵁ U₁.1).2
  have hV₁V : V₁ ≤ V.1 := fun x hx => (hV₁le hx).1
  have hV₁U₁ : V₁ ≤ f ⁻¹ᵁ U₁.1 := fun x hx => (hV₁le hx).2
  let V₁' : Z.affineOpens := ⟨V₁, hV₁⟩
  refine ⟨V₁, hV₁V, hzV₁, ?_⟩

  have hsurj : ∀ b : Γ(Y, U₁.1), ∃ c : Γ(X, W.1), (g.appLE W.1 U₁.1 hWU₁).hom c = b := by
    intro b
    refine ⟨(ψ.appIso U').inv.hom ((O.ι.appIso U').hom.hom b), ?_⟩
    have e : ∀ x, (ψ.appLE (ψ ''ᵁ U') U' (ψ.preimage_image_eq U').ge).hom ((ψ.appIso U').inv.hom x) = x := by
      intro x
      rw [← Scheme.Hom.appIso_hom', ← comp, Iso.inv_hom_id]
      rfl
    apply (ConcreteCategory.bijective_of_isIso (O.ι.appIso U').hom).1
    rw [Scheme.Hom.appIso_hom', ← comp, Scheme.Hom.appLE_comp_appLE]
    exact e _

  have key : ∀ b : Γ(Y, U₁.1), θZ.der V₁' ((f.appLE U₁.1 V₁ hV₁U₁).hom b) =
      (f.appLE U₁.1 V₁ hV₁U₁).hom (θY.der U₁ b) := by
    intro b
    obtain ⟨c, rfl⟩ := hsurj b
    rw [← comp, Scheme.Hom.appLE_comp_appLE, hZ W V₁', hY W U₁ hWU₁ c, ← comp, Scheme.Hom.appLE_comp_appLE]
  have lhs := θZ.map_restrict V V₁' hV₁V ((f.appLE U.1 V.1 hV).hom a)
  rw [← lhs, ← comp, Scheme.Hom.appLE_map, ← Scheme.Hom.map_appLE (i := (homOfLE hU₁U).op), comp, key,
    θY.map_restrict U U₁ hU₁U a, ← comp, Scheme.Hom.map_appLE]
  show _ = ((f.appLE U.1 V.1 hV) ≫ Z.presheaf.map (homOfLE hV₁V).op).hom _
  rw [Scheme.Hom.appLE_map]
  all_goals exact hV₁U₁

end Cancel

end Foliation.EquivariantResolution
