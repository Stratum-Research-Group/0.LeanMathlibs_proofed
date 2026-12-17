import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GenerationUnderPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pushout_generated {Z A B P : CommRingCat.{u}} {f : Z ⟶ A} {g : Z ⟶ B} {inl : A ⟶ P} {inr : B ⟶ P}
    (h : IsPushout f g inl inr) (p : P) :
    p ∈ Subring.closure (Set.range inl.hom ∪ Set.range inr.hom) := by
  set R : Subring P := Subring.closure (Set.range inl.hom ∪ Set.range inr.hom) with hR
  let a : A ⟶ CommRingCat.of R := CommRingCat.ofHom
    (inl.hom.codRestrict R (fun x => Subring.subset_closure (Or.inl ⟨x, rfl⟩)))
  let b : B ⟶ CommRingCat.of R := CommRingCat.ofHom
    (inr.hom.codRestrict R (fun x => Subring.subset_closure (Or.inr ⟨x, rfl⟩)))
  have hab : f ≫ a = g ≫ b := by
    ext z
    exact congrArg (fun φ => φ.hom z) h.w
  let ι : CommRingCat.of R ⟶ P := CommRingCat.ofHom R.subtype
  have hid : h.desc a b hab ≫ ι = 𝟙 P := by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc, Category.comp_id]; rfl
    · rw [← Category.assoc, h.inr_desc, Category.comp_id]; rfl
  have := congrArg (fun ψ => ψ.hom p) hid
  simp only [CommRingCat.id_apply] at this
  rw [← this]
  exact ((h.desc a b hab).hom p).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.isPullback_of_comp_mono {C : Type*} [Category C] {P X Y Z Z' : C} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} {m : Z ⟶ Z'} [Mono m] (h : IsPullback fst snd (f ≫ m) (g ≫ m)) :
    IsPullback fst snd f g := by
  have w : fst ≫ f = snd ≫ g := by
    rw [← cancel_mono m]; simpa using h.w
  refine IsPullback.of_isLimit (c := PullbackCone.mk fst snd w) ?_
  refine PullbackCone.IsLimit.mk _ (fun s => h.lift s.fst s.snd (by simp [s.condition_assoc]))
    (fun s => by simp) (fun s => by simp) (fun s l h1 h2 => ?_)
  apply h.hom_ext
  · simp [h1]
  · simp [h2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pullback_generated_by_projections {W X : Scheme.{u}} (π : W ⟶ X) [IsSeparated π] {U : X.Opens} (hU : IsAffineOpen U)
    {V1 V2 : W.Opens} (h1 : IsAffineOpen V1) (h2 : IsAffineOpen V2) (l1 : V1 ≤ π ⁻¹ᵁ U) (l2 : V2 ≤ π ⁻¹ᵁ U)
    (s : Γ(pullback V1.ι V2.ι, ⊤)) :
    s ∈ Subring.closure (Set.range (pullback.fst V1.ι V2.ι).appTop.hom ∪
      Set.range (pullback.snd V1.ι V2.ι).appTop.hom) := by
  have : IsAffine V1 := h1
  have : IsAffine V2 := h2
  have : IsAffine U := hU
  let g1 : V1.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (V1.ι ≫ π) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact l1 x.2)
  let g2 : V2.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (V2.ι ≫ π) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact l2 x.2)
  have hg1 : g1 ≫ U.ι = V1.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  have hg2 : g2 ≫ U.ι = V2.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  have key : ∀ (f' : V1.toScheme ⟶ X) (g' : V2.toScheme ⟶ X), f' = V1.ι ≫ π → g' = V2.ι ≫ π →
      IsPullback (pullback.fst (V1.ι ≫ π) (V2.ι ≫ π)) (pullback.snd _ _) f' g' := by
    rintro _ _ rfl rfl; exact IsPullback.of_hasPullback _ _
  have hQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.isPullback_of_comp_mono (key _ _ hg1 hg2)
  have : IsAffine (pullback (V1.ι ≫ π) (V2.ι ≫ π)) := IsAffine.of_isPullback hQ
  have hpo := isPushout_appTop_of_isPullback hQ
  let mm := pullback.map V1.ι V2.ι (V1.ι ≫ π) (V2.ι ≫ π) (𝟙 _) (𝟙 _) π (by simp) (by simp)
  have hcl : IsClosedImmersion mm :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (pullback_map_diagonal_isPullback V1.ι V2.ι π)
      inferInstance
  obtain ⟨-, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine mm
  obtain ⟨q, rfl⟩ := hsurj s
  have hq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pushout_generated hpo q
  have hf : (pullback.fst (V1.ι ≫ π) (V2.ι ≫ π)).appTop ≫ mm.appTop = (pullback.fst V1.ι V2.ι).appTop := by
    rw [← Scheme.Hom.comp_appTop]; congr 1; exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hs : (pullback.snd (V1.ι ≫ π) (V2.ι ≫ π)).appTop ≫ mm.appTop = (pullback.snd V1.ι V2.ι).appTop := by
    rw [← Scheme.Hom.comp_appTop]; congr 1; exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hle : Subring.map mm.appTop.hom
      (Subring.closure (Set.range (pullback.fst (V1.ι ≫ π) (V2.ι ≫ π)).appTop.hom ∪
        Set.range (pullback.snd (V1.ι ≫ π) (V2.ι ≫ π)).appTop.hom)) ≤
      Subring.closure (Set.range (pullback.fst V1.ι V2.ι).appTop.hom ∪
        Set.range (pullback.snd V1.ι V2.ι).appTop.hom) := by
    rw [RingHom.map_closure]
    apply Subring.closure_mono
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · left; exact ⟨x, by rw [← hf]; rfl⟩
    · right; exact ⟨x, by rw [← hs]; rfl⟩
  exact hle ⟨q, hq, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.closure_congr_opens {W : Scheme.{u}} {A B C A' B' C' : W.Opens} (eA : A = A') (eB : B = B') (eC : C = C')
    (hA : C ≤ A) (hB : C ≤ B) (hA' : C' ≤ A') (hB' : C' ≤ B')
    (H : ∀ s : Γ(W, C), s ∈ Subring.closure (Set.range (W.presheaf.map (homOfLE hA).op).hom ∪
      Set.range (W.presheaf.map (homOfLE hB).op).hom)) :
    ∀ s : Γ(W, C'), s ∈ Subring.closure (Set.range (W.presheaf.map (homOfLE hA').op).hom ∪
      Set.range (W.presheaf.map (homOfLE hB').op).hom) := by
  subst eA eB eC; exact H

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inf_generated_by_restrictions {W X : Scheme.{u}} (π : W ⟶ X) [IsSeparated π] {U : X.Opens} (hU : IsAffineOpen U)
    {V1 V2 : W.Opens} (h1 : IsAffineOpen V1) (h2 : IsAffineOpen V2) (l1 : V1 ≤ π ⁻¹ᵁ U) (l2 : V2 ≤ π ⁻¹ᵁ U) :
    IsAffineOpen (V1 ⊓ V2) ∧ ∀ s : Γ(W, V1 ⊓ V2), s ∈ Subring.closure
      (Set.range (W.presheaf.map (homOfLE (inf_le_left : V1 ⊓ V2 ≤ V1)).op).hom ∪
       Set.range (W.presheaf.map (homOfLE (inf_le_right : V1 ⊓ V2 ≤ V2)).op).hom) := by
  refine ⟨isAffineHom_diagonal_iff.mp inferInstance U hU V1 l1 V2 l2 h1 h2, ?_⟩
  have hP := IsOpenImmersion.isPullback (W.homOfLE (inf_le_left : V1 ⊓ V2 ≤ V1))
    (W.homOfLE (inf_le_right : V1 ⊓ V2 ≤ V2)) V1.ι V2.ι (by simp) (by ext x; simp; intro _; exact x.2)
  have main : ∀ s : Γ((V1 ⊓ V2 : W.Opens).toScheme, ⊤), s ∈ Subring.closure
      (Set.range (W.homOfLE (inf_le_left : V1 ⊓ V2 ≤ V1)).appTop.hom ∪
        Set.range (W.homOfLE (inf_le_right : V1 ⊓ V2 ≤ V2)).appTop.hom) := by
    intro s
    have hs : hP.isoPullback.hom.appTop (hP.isoPullback.inv.appTop s) = s := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]; rfl
    rw [← hs]
    have ht := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pullback_generated_by_projections π hU h1 h2 l1 l2 (hP.isoPullback.inv.appTop s)
    have hle : Subring.map hP.isoPullback.hom.appTop.hom
        (Subring.closure (Set.range (pullback.fst V1.ι V2.ι).appTop.hom ∪
          Set.range (pullback.snd V1.ι V2.ι).appTop.hom)) ≤
        Subring.closure (Set.range (W.homOfLE (inf_le_left : V1 ⊓ V2 ≤ V1)).appTop.hom ∪
          Set.range (W.homOfLE (inf_le_right : V1 ⊓ V2 ≤ V2)).appTop.hom) := by
      rw [RingHom.map_closure]
      apply Subring.closure_mono
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · left; refine ⟨x, ?_⟩
        have e := hP.isoPullback_hom_fst
        calc _ = (hP.isoPullback.hom ≫ pullback.fst V1.ι V2.ι).appTop.hom x := by rw [e]
          _ = _ := by rw [Scheme.Hom.comp_appTop]; rfl
      · right; refine ⟨x, ?_⟩
        have e := hP.isoPullback_hom_snd
        calc _ = (hP.isoPullback.hom ≫ pullback.snd V1.ι V2.ι).appTop.hom x := by rw [e]
          _ = _ := by rw [Scheme.Hom.comp_appTop]; rfl
    exact hle ⟨_, ht, rfl⟩
  simp only [Scheme.homOfLE_appTop] at main
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.closure_congr_opens (Scheme.Opens.ι_image_top _) (Scheme.Opens.ι_image_top _)
    (Scheme.Opens.ι_image_top _) _ _ _ _ main

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GenerationUnderPullback
