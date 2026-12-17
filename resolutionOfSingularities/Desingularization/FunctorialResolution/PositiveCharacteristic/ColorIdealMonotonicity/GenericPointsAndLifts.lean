import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ColorIdealMonotone
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GenericPointsAndLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.gammaSpecIso_comp_app_top_eq {X : Scheme.{u}} (C : Type u) [CommRing C] (φ : Γ(X, ⊤) →+* C)
    (g : Spec (CommRingCat.of C) ⟶ X) (hg : g ≫ X.toSpecΓ = Spec.map (CommRingCat.ofHom φ)) :
    (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom.comp g.appTop.hom = φ := by
  have h1 := congrArg (fun f => f.appTop) hg
  simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at h1
  have h2 : g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of C)).hom = CommRingCat.ofHom φ := by
    rw [← cancel_epi (Scheme.ΓSpecIso Γ(X, ⊤)).hom, ← Category.assoc, h1,
      Scheme.ΓSpecIso_naturality]
    rfl
  exact congrArg CommRingCat.Hom.hom h2

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isLocallyPrincipal_comap_of_map_eq_span {X : Scheme.{u}} [IsAffine X] (C : Type u) [CommRing C]
    (g : Spec (CommRingCat.of C) ⟶ X) (𝔞 : Ideal Γ(X, ⊤)) (t : C) (ht : t ∈ nonZeroDivisors C)
    (h : 𝔞.map ((Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom.comp g.appTop.hom) = Ideal.span {t}) :
    _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap g) := by
  intro x
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom :=
    Function.LeftInverse.injective (g := (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom)
      (fun y => by simp)
  refine ⟨⟨⊤, isAffineOpen_top _⟩, (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom t, trivial,
    mem_nonZeroDivisors_of_injective hinj (by simpa using ht), ?_⟩
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top]
  have e : g.appTop.hom = (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom.comp g.appTop.hom) := by
    ext y; simp
  rw [e, ← Ideal.map_map, h, Ideal.map_span, Set.image_singleton]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.generic_point_specializes {X : Scheme.{u}} [IsAffine X] [IsDomain Γ(X, ⊤)]
    (f : Spec (CommRingCat.of (FractionRing Γ(X, ⊤))) ⟶ X)
    (hf : f ≫ X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)))))
    (pt : Spec (CommRingCat.of (FractionRing Γ(X, ⊤)))) (x : X) : f pt ⤳ x := by
  have key : X.toSpecΓ (f pt) ⤳ X.toSpecΓ x := by
    rw [← Scheme.Hom.comp_apply, hf]
    refine (PrimeSpectrum.le_iff_specializes (R := Γ(X, ⊤)) _ _).mp ?_
    show Ideal.comap _ pt.asIdeal ≤ _
    have h0 : pt.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ _ pt.isPrime
    intro a ha
    rw [h0] at ha
    have ha' : algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) a = 0 := ha
    rw [(IsFractionRing.injective Γ(X, ⊤) (FractionRing Γ(X, ⊤))).eq_iff' (map_zero _)] at ha'
    rw [ha']; exact Ideal.zero_mem _
  exact (X.toSpecΓ.isOpenEmbedding.isInducing.specializes_iff).mp key

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.eq_of_isIso_restrict {Z Y S : Scheme.{u}} (p : Y ⟶ S) (G : S.Opens) [IsIso (p ∣_ G)]
    (a b : Z ⟶ Y) (hab : a ≫ p = b ≫ p) (hG : Set.range ⇑(a ≫ p) ⊆ G) : a = b := by
  have ha : Set.range ⇑a ⊆ Set.range ⇑(p ⁻¹ᵁ G).ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact hG ⟨z, rfl⟩
  have hb : Set.range ⇑b ⊆ Set.range ⇑(p ⁻¹ᵁ G).ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩
    show p (b z) ∈ G
    rw [← Scheme.Hom.comp_apply, ← hab]; exact hG ⟨z, rfl⟩
  let la := IsOpenImmersion.lift (p ⁻¹ᵁ G).ι a ha
  let lb := IsOpenImmersion.lift (p ⁻¹ᵁ G).ι b hb
  have e1 : la ≫ (p ∣_ G) = lb ≫ (p ∣_ G) := by
    rw [← cancel_mono G.ι, Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      ← Category.assoc, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, hab]
  have e2 : la = lb := by rwa [cancel_mono] at e1
  rw [← IsOpenImmersion.lift_fac (p ⁻¹ᵁ G).ι a ha, ← IsOpenImmersion.lift_fac (p ⁻¹ᵁ G).ι b hb]
  exact congrArg (· ≫ (p ⁻¹ᵁ G).ι) e2

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_lift_of_isIso_restrict {Z Y S : Scheme.{u}} (p : Y ⟶ S) (G : S.Opens)
    [IsIso (p ∣_ G)] (c : Z ⟶ S) (hG : Set.range ⇑c ⊆ G) :
    ∃ a : Z ⟶ Y, a ≫ p = c ∧ Set.range ⇑a ⊆ (p ⁻¹ᵁ G : Set Y) := by
  have hc : Set.range ⇑c ⊆ Set.range ⇑G.ι := by rw [Scheme.Opens.range_ι]; exact hG
  refine ⟨IsOpenImmersion.lift G.ι c hc ≫ inv (p ∣_ G) ≫ (p ⁻¹ᵁ G).ι, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      IsOpenImmersion.lift_fac]
  · rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact ((IsOpenImmersion.lift G.ι c hc ≫ inv (p ∣_ G)) z).2

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.specializes_of_dense {Y : Type*} [TopologicalSpace Y] {D : Set Y} (hD : Dense D) (w : Y)
    (h : ∀ z ∈ D, w ⤳ z) (z : Y) : w ⤳ z := by
  rw [specializes_iff_mem_closure]
  have hsub : D ⊆ closure {w} := fun z hz => specializes_iff_mem_closure.mp (h z hz)
  have hcl := closure_minimal hsub isClosed_closure
  rw [hD.closure_eq] at hcl
  exact hcl trivial

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GenericPointsAndLifts
