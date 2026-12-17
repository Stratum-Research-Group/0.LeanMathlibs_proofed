import Desingularization.FunctorialResolution.CanonicalBlowupTower.NormalizedBlowupsIso
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.LocalBlowupTower Desingularization.FunctorialResolution

variable {k : Type u} [Field k] {j : ℕ}

theorem pair_invariant (hBC : NormalizedBlowupLocalBaseChange.{u}) [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) (𝔞 𝔟 : Ideal Γ(W.scheme, ⊤))
    (h𝔞 : ∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, 𝔞.map b₁.f.appTop.hom = 𝔞.map b₂.f.appTop.hom)
    (h𝔟 : ∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, 𝔟.map b₁.f.appTop.hom = 𝔟.map b₂.f.appTop.hom)
    {ι₁ ι₂ : Type} (X1 : ι₁ → Subalgebra Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)))
    (X2 : ι₂ → Subalgebra Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)))
    (N1 : ι₁ → Set (FractionRing Γ(W.scheme, ⊤))) (N2 : ι₂ → Set (FractionRing Γ(W.scheme, ⊤)))
    (hN1 : ∀ k, N1 k ⊆ X1 k) (hN2 : ∀ k, N2 k ⊆ X2 k)
    {XX X₂ Nj : Scheme.{u}} (π₁ : XX ⟶ Spec (CommRingCat.of Γ(W.scheme, ⊤)))
    (e₁ : ∀ k, Spec (CommRingCat.of (X1 k)) ⟶ XX) [∀ k, IsOpenImmersion (e₁ k)] (hcov₁ : ∀ z, ∃ k q, e₁ k q = z)
    (he₁ : ∀ k, e₁ k ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap _ (X1 k))))
    (nn : XX.IdealSheafData)
    (hnn : ∀ k, nn.comap (e₁ k) = specIdealSheafOfIdeal (Ideal.span (((↑) : X1 k → FractionRing Γ(W.scheme, ⊤)) ⁻¹' N1 k)))
    (π₂ : X₂ ⟶ XX) (e₂ : ∀ k, Spec (CommRingCat.of (X2 k)) ⟶ X₂) [∀ k, IsOpenImmersion (e₂ k)]
    (hcov₂ : ∀ z, ∃ k q, e₂ k q = z)
    (he₂ : ∀ k, e₂ k ≫ π₂ ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap _ (X2 k))))
    (J' : X₂.IdealSheafData)
    (hJ' : ∀ k, J'.comap (e₂ k) = specIdealSheafOfIdeal (Ideal.span (((↑) : X2 k → FractionRing Γ(W.scheme, ⊤)) ⁻¹' N2 k)))
    (hπ₁ : IsNormalizedBlowup π₁ (specIdealSheafOfIdeal 𝔟)) (hπ₂ : IsNormalizedBlowup π₂ nn)
    (ν : Nj ⟶ (R.T W).stage j) [IsFinite ν] (hνN : IsNormalizedBlowup (ν ≫ (R.T W).toBase j) (Scheme.IdealSheafData.ofIdealTop 𝔞))
    (ρ₁ : XX ⟶ Nj) (hρ₁ : ρ₁ ≫ ν ≫ (R.T W).toBase j ≫ (@Scheme.isoSpec W.scheme hW).hom = π₁)
    (hag : ∀ (Y : Desingularization.Functorial.Variety k) (hY : IsAffine Y.scheme) (y : Y.scheme), R.IsGenericSingularPoint Y y → ∀ b₁ b₂ : SmoothMorphism Y W, b₁.f y = w →
      b₂.f y = w → ∀ (φ₁ φ₂ : FractionRing Γ(W.scheme, ⊤) →+* FractionRing Γ(Y.scheme, ⊤)),
        (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.f.appTop.hom x)) →
        (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.f.appTop.hom x)) →
        (∀ k k', SubmodulesAgreeAtPrime (primeOfPoint Y hY y).asIdeal
          ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (X1 k : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            φ₂ '' (X1 k' : Set (FractionRing Γ(W.scheme, ⊤))))) (φ₁ '' N1 k)).restrictScalars Γ(Y.scheme, ⊤))
          ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (X1 k : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            φ₂ '' (X1 k' : Set (FractionRing Γ(W.scheme, ⊤))))) (φ₂ '' N1 k')).restrictScalars Γ(Y.scheme, ⊤))) ∧
        (∀ k k', SubmodulesAgreeAtPrime (primeOfPoint Y hY y).asIdeal
          ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (X2 k : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            φ₂ '' (X2 k' : Set (FractionRing Γ(W.scheme, ⊤))))) (φ₁ '' N2 k)).restrictScalars Γ(Y.scheme, ⊤))
          ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (X2 k : Set (FractionRing Γ(W.scheme, ⊤)))) ∪
            φ₂ '' (X2 k' : Set (FractionRing Γ(W.scheme, ⊤))))) (φ₂ '' N2 k')).restrictScalars Γ(Y.scheme, ⊤))))
    (Y : Desingularization.Functorial.Variety k) (y : Y.scheme) (hy : R.IsGenericSingularPoint Y y) (a b : SmoothMorphism Y W) (ha : a.f y = w) (hb : b.f y = w) (d d' s : ℕ) :
    (towerPushforwardIdeal ν ρ₁ π₂ ((Scheme.IdealSheafData.ofIdealTop 𝔟).comap (ν ≫ (R.T W).toBase j))
      ((Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).comap (ν ≫ (R.T W).toBase j)) nn J' d d' s).comap
        (R.localSchemeMapOfEq a y w ha ≫ locToTower R W w) =
    (towerPushforwardIdeal ν ρ₁ π₂ ((Scheme.IdealSheafData.ofIdealTop 𝔟).comap (ν ≫ (R.T W).toBase j))
      ((Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).comap (ν ≫ (R.T W).toBase j)) nn J' d d' s).comap
        (R.localSchemeMapOfEq b y w hb ≫ locToTower R W w) := by
  classical
  have : IsLocallyNoetherian W.scheme := isLocallyNoetherian_variety W
  have : IsLocallyNoetherian Y.scheme := isLocallyNoetherian_variety Y
  have : IsReduced Y.scheme := Y.reduced
  have : IsLocallyNoetherian (Spec (Y.scheme.presheaf.stalk y)) := isLocallyNoetherian_spec_stalk y
  have : IsReduced (Spec (Y.scheme.presheaf.stalk y)) := isReduced_spec_stalk y
  have : IsProper ((R.T W).toBase j) :=
    Desingularization.FunctorialResolution.FunctorialBlowupTower.proper_projection R W j
  
  have hXb : IsNormalizedBlowup (ρ₁ ≫ ν ≫ (R.T W).toBase j) (Scheme.IdealSheafData.ofIdealTop 𝔟) := by
    have h := isNormalizedBlowup_comp_iso hπ₁ (@Scheme.isoSpec W.scheme hW).symm
    have e1 : π₁ ≫ (@Scheme.isoSpec W.scheme hW).symm.hom = ρ₁ ≫ ν ≫ (R.T W).toBase j := by
      rw [← hρ₁]; simp
    have e2 : (specIdealSheafOfIdeal 𝔟).comap (@Scheme.isoSpec W.scheme hW).symm.inv =
        Scheme.IdealSheafData.ofIdealTop 𝔟 := spec_ideal_comap_isoSpec W.scheme 𝔟
    rw [e1, e2] at h
    exact h
  have : IsProper ρ₁ := isProper_of_comp_isNormalizedBlowup ρ₁ (ν ≫ (R.T W).toBase j) hXb
  have : IsLocallyNoetherian XX := isLocallyNoetherian_of_isNormalizedBlowup hXb
  have : IsProper π₂ := isProper_of_comp_isNormalizedBlowup π₂ (𝟙 XX) (by simpa using hπ₂)
  have hsing : ∀ Y' : Desingularization.Functorial.Variety k, IsAffine Y'.scheme → ∀ b₁ b₂ : SmoothMorphism Y' W,
      (singularLocusIdeal R W).map b₁.f.appTop.hom = (singularLocusIdeal R W).map b₂.f.appTop.hom := by
    intro Y' hY' b₁ b₂
    rw [singular_locus_ideal_canonical k p j R W Y' hW hY' b₁, singular_locus_ideal_canonical k p j R W Y' hW hY' b₂]
  
  obtain ⟨Na, νa, fNa, Xa, ρa, fXa, X2a, πa, f2a, hNa, hXa, h2a, nNa, nXa, nπa⟩ :=
    side_normalized_blowups_base_change hBC R W w ν ρ₁ π₂ 𝔞 𝔟 nn hνN hXb hπ₂ Y y a ha
  obtain ⟨Nb, νb, fNb, Xb, ρb, fXb, X2b, πb, f2b, hNb, hXb', h2b, nNb, nXb, nπb⟩ :=
    side_normalized_blowups_base_change hBC R W w ν ρ₁ π₂ 𝔞 𝔟 nn hνN hXb hπ₂ Y y b hb
  have : Flat (R.localSchemeMapOfEq a y w ha ≫ locToTower R W w) := by
    have := flat_localization_map R a y w ha; have := flat_locToTower R W w; infer_instance
  have : Flat (R.localSchemeMapOfEq b y w hb ≫ locToTower R W w) := by
    have := flat_localization_map R b y w hb; have := flat_locToTower R W w; infer_instance
  rw [towerPushforwardIdeal_comap_flat hNa hXa h2a, towerPushforwardIdeal_comap_flat hNb hXb' h2b]
  
  have : IsFinite νb := MorphismProperty.of_isPullback (P := @IsFinite) hNb ‹IsFinite ν›
  have hIa := comap_canonical_ideal_eq hW 𝔞 h𝔞 y a b
  have hJa := comap_canonical_ideal_eq hW 𝔟 h𝔟 y a b
  have hSa := comap_canonical_ideal_eq hW (singularLocusIdeal R W) hsing y a b
  obtain ⟨eN, eX, hNe, hXe, hce⟩ := normalized_blowups_iso R Y y νa νb ρa ρb nNa
    (by rw [hIa]; exact nNb) nXa (by rw [hJa]; exact nXb)
  have hpa := (localization_map_isPullback R a y w ha).w
  have hpb := (localization_map_isPullback R b y w hb).w
  have kA : fNa ≫ ν ≫ (R.T W).toBase j =
      νa ≫ R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y ≫ a.f := by
    rw [reassoc_of% hNa.w]
    simp only [Category.assoc] at hpa ⊢
    rw [hpa]
  have kB : fNb ≫ ν ≫ (R.T W).toBase j =
      νb ≫ R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y ≫ b.f := by
    rw [reassoc_of% hNb.w]
    simp only [Category.assoc] at hpb ⊢
    rw [hpb]
  have kB' : eN.hom ≫ fNb ≫ ν ≫ (R.T W).toBase j =
      νa ≫ R.localSchemeToSpecStalk Y y ≫ Y.scheme.fromSpecStalk y ≫ b.f := by
    rw [kB, reassoc_of% hNe]
  have key : ∀ I : W.scheme.IdealSheafData,
      I.comap (Y.scheme.fromSpecStalk y ≫ a.f) = I.comap (Y.scheme.fromSpecStalk y ≫ b.f) →
      (I.comap (ν ≫ (R.T W).toBase j)).comap fNa = ((I.comap (ν ≫ (R.T W).toBase j)).comap fNb).comap eN.hom := by
    intro I hI
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [kA, kB']
    simpa only [Scheme.IdealSheafData.comap_comp] using
      congrArg (fun J => J.comap (νa ≫ R.localSchemeToSpecStalk Y y)) hI
  have hB := key _ hJa
  have hS := key _ hSa
  
  obtain ⟨U', hU'aff, hyU', -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have : IsAffine U' := hU'aff
  have : IsAffine (AffineOpenRestriction.openVariety Y U').scheme := inferInstance
  have : IsReduced (AffineOpenRestriction.openVariety Y U').scheme :=
    (AffineOpenRestriction.openVariety Y U').reduced
  have : IsLocallyNoetherian (AffineOpenRestriction.openVariety Y U').scheme :=
    isLocallyNoetherian_variety _
  have := flat_fromSpecStalkOfMem U' y hyU'
  have hgenV : R.IsGenericSingularPoint (AffineOpenRestriction.openVariety Y U') ⟨y, hyU'⟩ :=
    isGen_openVar R Y U' y hyU' hy
  have haV : (AffineOpenRestriction.openSmoothMorphism U' a).f ⟨y, hyU'⟩ = w := ha
  have hbV : (AffineOpenRestriction.openSmoothMorphism U' b).f ⟨y, hyU'⟩ = w := hb
  have hβ : ∀ (c : SmoothMorphism (AffineOpenRestriction.openVariety Y U') W) (x : Γ(W.scheme, ⊤)),
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(W.scheme, ⊤))).inv ≫
        (c.f ≫ (@Scheme.isoSpec W.scheme hW).hom).appTop).hom x = c.f.appTop.hom x := by
    intro c x
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, gammaSpecIso_inv_comp_isoSpec, Category.id_comp]
  have hnzW : ∀ c : SmoothMorphism (AffineOpenRestriction.openVariety Y U') W,
      nonZeroDivisors Γ(W.scheme, ⊤) ≤
        (nonZeroDivisors Γ((AffineOpenRestriction.openVariety Y U').scheme, ⊤)).comap c.f.appTop.hom := by
    intro c x hx
    have := c.smooth
    exact app_top_mem_nonZeroDivisors_of_smooth c.f hx
  have hφ : ∀ (c : SmoothMorphism (AffineOpenRestriction.openVariety Y U') W) (x : Γ(W.scheme, ⊤)),
      (IsLocalization.map (S := FractionRing Γ(W.scheme, ⊤))
        (FractionRing Γ((AffineOpenRestriction.openVariety Y U').scheme, ⊤)) c.f.appTop.hom (hnzW c))
        (algebraMap _ _ x) = algebraMap _ _ (c.f.appTop.hom x) :=
    fun c x => IsLocalization.map_eq (hnzW c) x
  have hagree := hag (AffineOpenRestriction.openVariety Y U') inferInstance ⟨y, hyU'⟩ hgenV
    (AffineOpenRestriction.openSmoothMorphism U' a) (AffineOpenRestriction.openSmoothMorphism U' b) haV hbV
    _ _ (hφ _) (hφ _)
  
  have hmaxGen : ∀ {Z : Scheme.{u}} (g : Z ⟶ Spec (Y.scheme.presheaf.stalk y)),
      (∀ z : Z, IsMaximalPoint z → IsMaximalPoint (g z)) →
      ∀ z : Z, IsMaximalPoint z → IsMaximalPoint ((g ≫ U'.fromSpecStalkOfMem y hyU') z) :=
    fun g hg z hz => isMaximalPoint_of_flat (U'.fromSpecStalkOfMem y hyU') (hg z hz)
  have hnzdGen : ∀ {Z : Scheme.{u}} (g : Z ⟶ Spec (Y.scheme.presheaf.stalk y)), IsNormalScheme Z →
      (∀ z : Z, IsMaximalPoint z → IsMaximalPoint (g z)) →
      ∀ z : Z, ∀ t ∈ nonZeroDivisors Γ((AffineOpenRestriction.openVariety Y U').scheme, ⊤),
        ((g ≫ U'.fromSpecStalkOfMem y hyU').appTop ≫ Z.presheaf.germ ⊤ z trivial).hom t ∈
          nonZeroDivisors (Z.presheaf.stalk z) := by
    intro Z g hZ hg z t ht
    have := (hZ z).1
    exact mem_nonZeroDivisors_stalk_of_isMaximalPoint (U := (AffineOpenRestriction.openVariety Y U').scheme)
      (g ≫ U'.fromSpecStalkOfMem y hyU') (hmaxGen g hg) z t ht
  have hunitGen : ∀ {Z : Scheme.{u}} (g : Z ⟶ Spec (Y.scheme.presheaf.stalk y)),
      ∀ s ∉ (primeOfPoint (AffineOpenRestriction.openVariety Y U') inferInstance ⟨y, hyU'⟩).asIdeal,
      ∀ z : Z, IsUnit (((g ≫ U'.fromSpecStalkOfMem y hyU').appTop ≫ Z.presheaf.germ ⊤ z trivial).hom s) := by
    intro Z g s hs z
    rw [Scheme.Hom.comp_appTop, Category.assoc, CommRingCat.hom_comp]
    exact (isUnit_fromSpecStalkOfMem_app_top U' y hyU' s hs).map
      (CommRingCat.Hom.hom (Scheme.Hom.appTop g ≫ Z.presheaf.germ ⊤ z trivial))
  
  have : IsLocallyNoetherian Xa := isLocallyNoetherian_of_isNormalizedBlowup nXa
  have hXaN := isNormal_of_isNormalizedBlowup nXa
  have : IsReduced Xa := isReduced_of_isNormal hXaN
  have hmaxX : ∀ z : Xa, IsMaximalPoint z →
      IsMaximalPoint ((ρa ≫ νa ≫ R.localSchemeToSpecStalk Y y) z) :=
    fun z hz => isMaximalPoint_of_isNormalizedBlowup nXa hz
  have haC : fXa ≫ π₁ = ((ρa ≫ νa ≫ R.localSchemeToSpecStalk Y y) ≫ U'.fromSpecStalkOfMem y hyU') ≫
      ((AffineOpenRestriction.openSmoothMorphism U' a).f ≫ (@Scheme.isoSpec W.scheme hW).hom) := by
    rw [← hρ₁, reassoc_of% hXa.w, reassoc_of% kA]
    change _ = _ ≫ ((U'.ι ≫ a.f) ≫ _)
    simp only [Category.assoc]
    rw [← Category.assoc (U'.fromSpecStalkOfMem y hyU') U'.ι, Scheme.Opens.fromSpecStalkOfMem_ι]
  have hbC : eX.hom ≫ fXb ≫ π₁ = ((ρa ≫ νa ≫ R.localSchemeToSpecStalk Y y) ≫ U'.fromSpecStalkOfMem y hyU') ≫
      ((AffineOpenRestriction.openSmoothMorphism U' b).f ≫ (@Scheme.isoSpec W.scheme hW).hom) := by
    rw [← hρ₁, reassoc_of% hXb'.w, reassoc_of% kB]
    simp only [Category.assoc] at hce ⊢
    rw [reassoc_of% hce]
    have hfb : (AffineOpenRestriction.openSmoothMorphism U' b).f = U'.ι ≫ b.f := rfl
    simp only [hfb, Category.assoc]
    rw [← Category.assoc (U'.fromSpecStalkOfMem y hyU') U'.ι, Scheme.Opens.fromSpecStalkOfMem_ι]
  have hβa : ∀ x ∈ nonZeroDivisors Γ(W.scheme, ⊤),
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(W.scheme, ⊤))).inv ≫
        ((AffineOpenRestriction.openSmoothMorphism U' a).f ≫ (@Scheme.isoSpec W.scheme hW).hom).appTop).hom x ∈
        nonZeroDivisors Γ((AffineOpenRestriction.openVariety Y U').scheme, ⊤) := by
    intro x hx; rw [hβ]; exact hnzW _ hx
  have hβb : ∀ x ∈ nonZeroDivisors Γ(W.scheme, ⊤),
      ((Scheme.ΓSpecIso (CommRingCat.of Γ(W.scheme, ⊤))).inv ≫
        ((AffineOpenRestriction.openSmoothMorphism U' b).f ≫ (@Scheme.isoSpec W.scheme hW).hom).appTop).hom x ∈
        nonZeroDivisors Γ((AffineOpenRestriction.openVariety Y U').scheme, ⊤) := by
    intro x hx; rw [hβ]; exact hnzW _ hx
  have hφa : ∀ x, (IsLocalization.map (S := FractionRing Γ(W.scheme, ⊤))
        (FractionRing Γ((AffineOpenRestriction.openVariety Y U').scheme, ⊤))
        (AffineOpenRestriction.openSmoothMorphism U' a).f.appTop.hom (hnzW _)) (algebraMap _ _ x) =
      algebraMap _ _ (((Scheme.ΓSpecIso (CommRingCat.of Γ(W.scheme, ⊤))).inv ≫
        ((AffineOpenRestriction.openSmoothMorphism U' a).f ≫ (@Scheme.isoSpec W.scheme hW).hom).appTop).hom x) := by
    intro x; rw [hβ]; exact hφ _ x
  have hφb : ∀ x, (IsLocalization.map (S := FractionRing Γ(W.scheme, ⊤))
        (FractionRing Γ((AffineOpenRestriction.openVariety Y U').scheme, ⊤))
        (AffineOpenRestriction.openSmoothMorphism U' b).f.appTop.hom (hnzW _)) (algebraMap _ _ x) =
      algebraMap _ _ (((Scheme.ΓSpecIso (CommRingCat.of Γ(W.scheme, ⊤))).inv ≫
        ((AffineOpenRestriction.openSmoothMorphism U' b).f ≫ (@Scheme.isoSpec W.scheme hW).hom).appTop).hom x) := by
    intro x; rw [hβ]; exact hφ _ x
  have hn : nn.comap fXa = (nn.comap fXb).comap eX.hom :=
    chart_agree π₁ X1 e₁ hcov₁ he₁ nn N1 hN1 hnn _ _ fXa fXb eX _ haC hbC
      (hnzdGen _ hXaN hmaxX) hβa hβb _ _ hφa hφb _ (hunitGen _) hagree.1
  
  have nπb' : IsNormalizedBlowup (πb ≫ eX.inv) (nn.comap fXa) := by
    have h := isNormalizedBlowup_comp_iso nπb eX.symm
    rw [hn]
    exact h
  obtain ⟨e2, he2⟩ := normalizedBlowup_unique nπa nπb'
  have h2e : e2.hom ≫ πb = πa ≫ eX.hom := by
    rw [← he2]; simp
  have hX2N := isNormal_of_isNormalizedBlowup nπa
  have hmaxX2 : ∀ z : X2a, IsMaximalPoint z →
      IsMaximalPoint ((πa ≫ ρa ≫ νa ≫ R.localSchemeToSpecStalk Y y) z) :=
    fun z hz => hmaxX _ (isMaximalPoint_of_isNormalizedBlowup nπa hz)
  have ha2C : f2a ≫ π₂ ≫ π₁ = ((πa ≫ ρa ≫ νa ≫ R.localSchemeToSpecStalk Y y) ≫ U'.fromSpecStalkOfMem y hyU') ≫
      ((AffineOpenRestriction.openSmoothMorphism U' a).f ≫ (@Scheme.isoSpec W.scheme hW).hom) := by
    rw [reassoc_of% h2a.w, haC]
    simp only [Category.assoc]
  have hb2C : e2.hom ≫ f2b ≫ π₂ ≫ π₁ = ((πa ≫ ρa ≫ νa ≫ R.localSchemeToSpecStalk Y y) ≫ U'.fromSpecStalkOfMem y hyU') ≫
      ((AffineOpenRestriction.openSmoothMorphism U' b).f ≫ (@Scheme.isoSpec W.scheme hW).hom) := by
    rw [reassoc_of% h2b.w, reassoc_of% h2e, hbC]
    simp only [Category.assoc]
  have hJ : J'.comap f2a = (J'.comap f2b).comap e2.hom :=
    chart_agree (π₂ ≫ π₁) X2 e₂ hcov₂ he₂ J' N2 hN2 hJ' _ _ f2a f2b e2 _ ha2C hb2C
      (hnzdGen _ hX2N hmaxX2) hβa hβb _ _ hφa hφb _ (hunitGen _) hagree.2
  exact towerPushforwardIdeal_congr_iso eN eX e2 hNe hXe h2e hB hS hn hJ d d' s

end Desingularization.FunctorialResolution.CanonicalBlowupTower
