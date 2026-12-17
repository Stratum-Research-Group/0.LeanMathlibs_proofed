import Mathlib
import Foliation.EquivariantResolution.DerivationLiftLocalIsoStatement
import Foliation.EquivariantResolution.DerivationOnOpensRange

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

set_option linter.style.haveILetI false

namespace Foliation.EquivariantResolution

open Statement

theorem derivationLiftAddSub : DerivationLiftAddSub.{u} := by
  intro k _ X Y p q f θ₁ θ₂ η₁ η₂ h₁ h₂
  refine ⟨fun U V e a => ?_, fun U V e a => ?_⟩
  · show η₁.der V ((f.appLE U.1 V.1 e).hom a) + η₂.der V ((f.appLE U.1 V.1 e).hom a) =
      (f.appLE U.1 V.1 e).hom (θ₁.der U a + θ₂.der U a)
    rw [h₁, h₂, map_add]
  · show η₁.der V ((f.appLE U.1 V.1 e).hom a) - η₂.der V ((f.appLE U.1 V.1 e).hom a) =
      (f.appLE U.1 V.1 e).hom (θ₁.der U a - θ₂.der U a)
    rw [h₁, h₂, map_sub]

theorem preservesMarkedImageIdeal : PreservesMarkedImageIdeal.{u} := by
  intro k _ X p θ I θbar Jbar hlift _ hpres U a ha
  rw [Desingularization.Blowup.schemeImageIdeal_eq_ker, Scheme.Hom.ker_apply] at ha ⊢
  rw [RingHom.mem_ker] at ha ⊢
  change (Jbar.subschemeι.app (I.subschemeι ⁻¹ᵁ U.1)).hom ((I.subschemeι.app U.1).hom a) = 0 at ha
  change (Jbar.subschemeι.app (I.subschemeι ⁻¹ᵁ U.1)).hom ((I.subschemeι.app U.1).hom (θ.der U a)) = 0
  let V : I.subscheme.affineOpens := ⟨I.subschemeι ⁻¹ᵁ U.1, U.2.preimage _⟩
  have hker := Jbar.ker_subschemeι_app V
  have ha' : (I.subschemeι.app U.1).hom a ∈ Jbar.ideal V := by
    rw [← hker]
    exact ha
  have h1 := hpres V _ ha'
  rw [← hker, RingHom.mem_ker] at h1
  have hl := hlift U V le_rfl a
  rw [Scheme.Hom.appLE_eq_app] at hl
  rw [← hl]
  exact h1

theorem existsUniqueLiftLocalIso : ExistsUniqueLiftLocalIso.{u} := by
  intro k _ X Y p f hloc θ
  let B : Y.affineOpens → Prop := fun W => ∃ (O : X.affineOpens) (e : W.1 ≤ f ⁻¹ᵁ O.1),
    Function.Bijective (f.appLE O.1 W.1 e).hom ∧ ∀ U : X.Opens, W.1 ≤ f ⁻¹ᵁ U → O.1 ≤ U
  have hB : ∀ (V : Y.affineOpens) (y : Y), y ∈ V.1 → ∃ W : Y.affineOpens, B W ∧ y ∈ W.1 ∧ W.1 ≤ V.1 := by
    intro V y hy
    obtain ⟨Vy, hyVy, hVy⟩ := hloc y
    haveI := hVy
    obtain ⟨W', hyW', hW'⟩ :=
      exists_affineOpen_mem_le (X := Vy.toScheme) (x := ⟨y, hyVy⟩) (O := Vy.ι ⁻¹ᵁ V.1) hy
    obtain ⟨e, hbij, hmin⟩ := exists_appLE_bijective_image_of_isOpenImmersion_comp f Vy W'
    refine ⟨⟨Vy.ι ''ᵁ W'.1, W'.2.image_of_isOpenImmersion _⟩,
      ⟨⟨(Vy.ι ≫ f) ''ᵁ W'.1, W'.2.image_of_isOpenImmersion _⟩, e, hbij, hmin⟩,
      ⟨⟨y, hyVy⟩, hyW', rfl⟩, ?_⟩
    exact (Vy.ι.image_mono hW').trans (Vy.ι.image_preimage_le V.1)
  have hB' : ∀ W : Y.affineOpens, B W → ∃ (O : X.affineOpens) (e : W.1 ≤ f ⁻¹ᵁ O.1),
      Function.Bijective (f.appLE O.1 W.1 e).hom ∧ ∀ U : X.Opens, W.1 ≤ f ⁻¹ᵁ U → O.1 ≤ U :=
    fun W hW => hW
  choose O e hbij hmin using hB'
  have h0 : ∀ W hW, θ.der (O W hW) 0 = 0 := fun W hW => by simpa using (θ.isElementaryDerivation_der (O W hW)).1 0 0
  have qd := fun (W : Y.affineOpens) (hW : B W) =>
    exists_der_quotient_of_surjective (f.appLE (O W hW).1 W.1 (e W hW)).hom (hbij W hW).2 (θ.der (O W hW))
      (θ.isElementaryDerivation_der (O W hW)).1 (θ.isElementaryDerivation_der (O W hW)).2.1
      (fun a ha => by
        have := (hbij W hW).1 (ha.trans (map_zero _).symm)
        subst this
        rw [h0, map_zero])
  let δ : ∀ W : Y.affineOpens, B W → Γ(Y, W.1) → Γ(Y, W.1) := fun W hW b =>
    (f.appLE (O W hW).1 W.1 (e W hW)).hom (θ.der (O W hW) (Function.surjInv (hbij W hW).2 b))
  refine existsUnique_lift_of_affineBasis f θ B hB δ ?_ ?_ ?_
  · intro W hW
    refine ⟨(qd W hW).2.1, (qd W hW).2.2, fun c => ?_⟩
    show (f.appLE (O W hW).1 W.1 (e W hW)).hom
      (θ.der (O W hW) (Function.surjInv (hbij W hW).2 (Hironaka.sectionsAlgebraMap k (f ≫ p) W.1 c))) = 0
    rw [← appLE_sectionsAlgebraMap k p f (e W hW) c, (qd W hW).1, (θ.isElementaryDerivation_der (O W hW)).2.2, map_zero]
  · intro W hW U e' a
    have hOU := hmin W hW U.1 e'
    rw [← appLE_presheafMap_homOfLE f hOU (e W hW) a, ← appLE_presheafMap_homOfLE f hOU (e W hW) (θ.der U a)]
    show (f.appLE (O W hW).1 W.1 (e W hW)).hom (θ.der (O W hW) (Function.surjInv (hbij W hW).2
      ((f.appLE (O W hW).1 W.1 (e W hW)).hom ((X.presheaf.map (homOfLE hOU).op).hom a)))) = _
    rw [(qd W hW).1, θ.map_restrict U (O W hW) hOU a]
  · intro W hW
    exact ⟨O W hW, e W hW, (hbij W hW).2⟩

theorem preservesIffComapOfSurjectiveLocalIso : PreservesIffComapOfSurjectiveLocalIso.{u} := by
  intro k _ X Y p q f hsurj hloc θ θY hlift I
  refine ⟨fun h => preservesComapOfLift k X Y p q f θ θY I hlift h, fun h V a ha => ?_⟩
  apply mem_idealSheafData_ideal_of_locally_mem
  intro x hx
  obtain ⟨y, rfl⟩ := hsurj x
  obtain ⟨Vy, hyVy, hVy⟩ := hloc y
  haveI := hVy
  obtain ⟨W', hyW', hW'⟩ :=
    exists_affineOpen_mem_le (X := Vy.toScheme) (x := ⟨y, hyVy⟩) (O := (Vy.ι ≫ f) ⁻¹ᵁ V.1) hx
  obtain ⟨e, hbij, -⟩ := exists_appLE_bijective_image_of_isOpenImmersion_comp f Vy W'
  let O : X.affineOpens := ⟨(Vy.ι ≫ f) ''ᵁ W'.1, W'.2.image_of_isOpenImmersion _⟩
  let W : Y.affineOpens := ⟨Vy.ι ''ᵁ W'.1, W'.2.image_of_isOpenImmersion _⟩
  have hOV : O.1 ≤ V.1 := image_le_of_le_preimage _ hW'
  refine ⟨O, hOV, ⟨⟨y, hyVy⟩, hyW', rfl⟩, ?_⟩
  rw [← θ.map_restrict V O hOV a]
  have hra : (X.presheaf.map (homOfLE hOV).op).hom a ∈ I.ideal O :=
    I.ideal_le_comap_ideal (show O ≤ V from hOV) ha
  have h1 : (f.appLE O.1 W.1 e).hom ((X.presheaf.map (homOfLE hOV).op).hom a) ∈ (I.comap f).ideal W :=
    Scheme.IdealSheafData.appLE_mem_comap_ideal I f O W e hra
  have h2 := h W _ h1
  rw [hlift O W e, Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f O W e] at h2
  rw [← Ideal.comap_map_of_bijective _ hbij (I := I.ideal O)]
  exact Ideal.mem_comap.mpr h2

theorem existsUniqueInducedOnSubscheme : ExistsUniqueInducedOnSubscheme.{u} := by
  intro k _ X p θ I hpres
  have hB : ∀ (V : I.subscheme.affineOpens) (y : I.subscheme), y ∈ V.1 →
      ∃ W : I.subscheme.affineOpens, (∃ U : X.affineOpens, W.1 = I.subschemeι ⁻¹ᵁ U.1) ∧
        y ∈ W.1 ∧ W.1 ≤ V.1 := by
    intro V y hy
    obtain ⟨O, hO, hOV⟩ := I.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp V.1.isOpen
    have hyO : I.subschemeι.base y ∈ (⟨O, hO⟩ : X.Opens) := by
      show y ∈ I.subschemeι.base ⁻¹' O
      rw [hOV]
      exact hy
    obtain ⟨U, hyU, hUO⟩ := exists_affineOpen_mem_le hyO
    refine ⟨⟨I.subschemeι ⁻¹ᵁ U.1, U.2.preimage _⟩, ⟨U, rfl⟩, hyU, ?_⟩
    intro z hz
    show z ∈ (V.1 : Set I.subscheme)
    rw [← hOV]
    exact hUO hz
  have key : ∀ W : I.subscheme.affineOpens, (∃ U : X.affineOpens, W.1 = I.subschemeι ⁻¹ᵁ U.1) →
      ∃ (U : X.affineOpens) (hWU : W.1 = I.subschemeι ⁻¹ᵁ U.1) (e : W.1 ≤ I.subschemeι ⁻¹ᵁ U.1),
        Function.Surjective (I.subschemeι.appLE U.1 W.1 e).hom ∧
        RingHom.ker (I.subschemeι.appLE U.1 W.1 e).hom = I.ideal U :=
    fun W ⟨U, hU⟩ => ⟨U, hU, hU.le, subschemeι_appLE_surjective_and_ker I U W.1 hU hU.le⟩
  choose Uo hWU eo hso hko using key
  have hkerp : ∀ W hW a, (I.subschemeι.appLE (Uo W hW).1 W.1 (eo W hW)).hom a = 0 →
      (I.subschemeι.appLE (Uo W hW).1 W.1 (eo W hW)).hom (θ.der (Uo W hW) a) = 0 := by
    intro W hW a ha
    rw [← RingHom.mem_ker, hko] at ha ⊢
    exact hpres _ a ha
  have qd := fun (W : I.subscheme.affineOpens) (hW : ∃ U : X.affineOpens, W.1 = I.subschemeι ⁻¹ᵁ U.1) =>
    exists_der_quotient_of_surjective (I.subschemeι.appLE (Uo W hW).1 W.1 (eo W hW)).hom (hso W hW) (θ.der (Uo W hW))
      (θ.isElementaryDerivation_der (Uo W hW)).1 (θ.isElementaryDerivation_der (Uo W hW)).2.1 (hkerp W hW)
  let δ : ∀ W : I.subscheme.affineOpens, (∃ U : X.affineOpens, W.1 = I.subschemeι ⁻¹ᵁ U.1) →
      Γ(I.subscheme, W.1) → Γ(I.subscheme, W.1) := fun W hW b =>
    (I.subschemeι.appLE (Uo W hW).1 W.1 (eo W hW)).hom
      (θ.der (Uo W hW) (Function.surjInv (hso W hW) b))
  refine existsUnique_lift_of_affineBasis I.subschemeι θ _ hB δ ?_ ?_ ?_
  · intro W hW
    refine ⟨(qd W hW).2.1, (qd W hW).2.2, fun c => ?_⟩
    show (I.subschemeι.appLE (Uo W hW).1 W.1 (eo W hW)).hom (θ.der (Uo W hW) (Function.surjInv (hso W hW)
      (Hironaka.sectionsAlgebraMap k (I.subschemeι ≫ p) W.1 c))) = 0
    rw [← appLE_sectionsAlgebraMap k p I.subschemeι (eo W hW) c, (qd W hW).1, (θ.isElementaryDerivation_der (Uo W hW)).2.2, map_zero]
  ·
    intro W hW U' e' a'
    obtain ⟨a, ha⟩ := hso W hW ((I.subschemeι.appLE U'.1 W.1 e').hom a')
    show (I.subschemeι.appLE (Uo W hW).1 W.1 (eo W hW)).hom (θ.der (Uo W hW) (Function.surjInv (hso W hW)
      ((I.subschemeι.appLE U'.1 W.1 e').hom a'))) = _
    rw [← ha, (qd W hW).1]
    apply sections_ext_of_locally_eq
    intro y hy
    have hyU : I.subschemeι.base y ∈ (Uo W hW).1 ⊓ U'.1 := ⟨eo W hW hy, e' hy⟩
    obtain ⟨D, hyD, hD⟩ := exists_affineOpen_mem_le hyU
    have hDU : D.1 ≤ (Uo W hW).1 := hD.trans inf_le_left
    have hDU' : D.1 ≤ U'.1 := hD.trans inf_le_right
    have hW' : I.subschemeι ⁻¹ᵁ D.1 ≤ W.1 := by
      rw [hWU W hW]
      exact fun z hz => hDU hz
    refine ⟨I.subschemeι ⁻¹ᵁ D.1, hW', hyD, ?_⟩
    have eD : I.subschemeι ⁻¹ᵁ D.1 ≤ I.subschemeι ⁻¹ᵁ D.1 := le_rfl
    rw [presheafMap_appLE, presheafMap_appLE, ← appLE_presheafMap_homOfLE I.subschemeι hDU eD, ← appLE_presheafMap_homOfLE I.subschemeι hDU' eD,
      ← θ.map_restrict (Uo W hW) D hDU, ← θ.map_restrict U' D hDU']
    have hk : (I.subschemeι.appLE D.1 (I.subschemeι ⁻¹ᵁ D.1) eD).hom
        ((X.presheaf.map (homOfLE hDU).op).hom a - (X.presheaf.map (homOfLE hDU').op).hom a') = 0 := by
      rw [map_sub, appLE_presheafMap_homOfLE, appLE_presheafMap_homOfLE, sub_eq_zero, ← presheafMap_appLE I.subschemeι (eo W hW) hW',
        ← presheafMap_appLE I.subschemeι e' hW', ha]
    have hkD := (subschemeι_appLE_surjective_and_ker I D (I.subschemeι ⁻¹ᵁ D.1) rfl eD).2
    rw [← RingHom.mem_ker, hkD] at hk
    have hθk := hpres D _ hk
    rw [← hkD, RingHom.mem_ker, (θ.isElementaryDerivation_der D).map_sub, map_sub, sub_eq_zero] at hθk
    exact hθk
  · intro W hW
    exact ⟨Uo W hW, eo W hW, hso W hW⟩

section Coprod

variable {k : Type u} [Field k] {X₁ X₂ : Scheme.{u}} {p : (X₁ ⨿ X₂) ⟶ Spec (CommRingCat.of k)}

open Classical in

noncomputable def coprodGlueDer (θ₁ : SchemeDerivation k X₁ (coprod.inl ≫ p))
    (θ₂ : SchemeDerivation k X₂ (coprod.inr ≫ p)) (W : (X₁ ⨿ X₂).affineOpens)
    (hW : W.1 ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange ∨ W.1 ≤ (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).opensRange) :
    Γ(X₁ ⨿ X₂, W.1) → Γ(X₁ ⨿ X₂, W.1) :=
  if h : W.1 ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange then derOnOpensRange coprod.inl θ₁ W h
  else derOnOpensRange coprod.inr θ₂ W (hW.resolve_left h)

theorem sections_eq_of_le_coprod_inl_inr (W : (X₁ ⨿ X₂).Opens) (h₁ : W ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange)
    (h₂ : W ≤ (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).opensRange) (s t : Γ(X₁ ⨿ X₂, W)) : s = t := by
  apply sections_ext_of_locally_eq
  intro x hx
  exfalso
  have : x ∈ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange ⊓ (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).opensRange :=
    ⟨h₁ hx, h₂ hx⟩
  rw [(isCompl_opensRange_inl_inr X₁ X₂).inf_eq_bot] at this
  exact this

end Coprod

theorem existsUniqueCoprodDerivation : ExistsUniqueCoprodDerivation.{u} := by
  intro k _ X₁ X₂ p θ₁ θ₂
  have hB : ∀ (V : (X₁ ⨿ X₂).affineOpens) (x : (X₁ ⨿ X₂ : Scheme.{u})), x ∈ V.1 →
      ∃ W : (X₁ ⨿ X₂).affineOpens, (W.1 ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange ∨
        W.1 ≤ (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).opensRange) ∧ x ∈ W.1 ∧ W.1 ≤ V.1 := by
    intro V x hx
    have hx' : x ∈ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange ⊔ (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).opensRange := by
      rw [(isCompl_opensRange_inl_inr X₁ X₂).sup_eq_top]
      trivial
    rcases hx' with h | h
    · obtain ⟨W, hxW, hW⟩ := exists_affineOpen_mem_le (show x ∈ V.1 ⊓ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange from ⟨hx, h⟩)
      exact ⟨W, Or.inl (hW.trans inf_le_right), hxW, hW.trans inf_le_left⟩
    · obtain ⟨W, hxW, hW⟩ := exists_affineOpen_mem_le (show x ∈ V.1 ⊓ (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).opensRange from ⟨hx, h⟩)
      exact ⟨W, Or.inr (hW.trans inf_le_right), hxW, hW.trans inf_le_left⟩
  have hδ : ∀ W hW, letI := Hironaka.sectionsAlgebra k p W.1
      ∃ D : Derivation k Γ(X₁ ⨿ X₂, W.1) Γ(X₁ ⨿ X₂, W.1), ⇑D = coprodGlueDer θ₁ θ₂ W hW := by
    intro W hW
    apply (derivation_exists_iff_isElementaryDerivation _ _).mpr
    by_cases h : W.1 ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange
    · rw [coprodGlueDer, dif_pos h]
      exact derOnOpensRange_isElementaryDerivation _ _ rfl W h
    · rw [coprodGlueDer, dif_neg h]
      exact derOnOpensRange_isElementaryDerivation _ _ rfl W _
  have hc : ∀ (W₁ W₂ : (X₁ ⨿ X₂).affineOpens) h₁ h₂ (h : W₂.1 ≤ W₁.1) (b : Γ(X₁ ⨿ X₂, W₁.1)),
      coprodGlueDer θ₁ θ₂ W₂ h₂ (((X₁ ⨿ X₂).presheaf.map (homOfLE h).op).hom b) =
        ((X₁ ⨿ X₂).presheaf.map (homOfLE h).op).hom (coprodGlueDer θ₁ θ₂ W₁ h₁ b) := by
    intro W₁ W₂ h₁ h₂ h b
    by_cases c1 : W₁.1 ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange
    · have c2 : W₂.1 ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange := h.trans c1
      rw [coprodGlueDer, coprodGlueDer, dif_pos c1, dif_pos c2]
      exact derOnOpensRange_presheafMap _ _ W₁ W₂ c1 c2 h b
    · by_cases c2 : W₂.1 ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange
      · exact sections_eq_of_le_coprod_inl_inr W₂.1 c2 (h.trans (h₁.resolve_left c1)) _ _
      · rw [coprodGlueDer, coprodGlueDer, dif_neg c1, dif_neg c2]
        exact derOnOpensRange_presheafMap _ _ W₁ W₂ _ _ h b
  obtain ⟨Θ, hΘ, huniq⟩ := existsUniqueDerGlueOfAffineBasis k (X₁ ⨿ X₂) p _ hB (coprodGlueDer θ₁ θ₂) hδ hc
  have l₁ : θ₁.IsLift coprod.inl Θ := by
    apply isLift_of_der_eq_derOnOpensRange
    intro W hW
    rw [hΘ W (Or.inl hW), coprodGlueDer, dif_pos hW]
  have l₂ : θ₂.IsLift coprod.inr Θ := by
    apply isLift_of_der_eq_derOnOpensRange
    intro W hW
    rw [hΘ W (Or.inr hW), coprodGlueDer]
    by_cases c : W.1 ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange
    · funext b
      exact sections_eq_of_le_coprod_inl_inr W.1 c hW _ _
    · rw [dif_neg c]
  refine ⟨Θ, ⟨l₁, l₂⟩, fun Θ' ⟨h₁, h₂⟩ => huniq Θ' fun W hW => ?_⟩
  by_cases c : W.1 ≤ (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).opensRange
  · rw [coprodGlueDer, dif_pos c]
    exact eq_derOnOpensRange _ _ W c _ fun b => (h₁ W (preimageAffineOpen coprod.inl W c) le_rfl b).symm
  · rw [coprodGlueDer, dif_neg c]
    exact eq_derOnOpensRange _ _ W _ _ fun b => (h₂ W (preimageAffineOpen coprod.inr W _) le_rfl b).symm

end Foliation.EquivariantResolution
