import Desingularization.FunctorialResolution.BaseChangeTheorem
import Desingularization.FunctorialResolution.CanonicalBlowupTower.ChartStalks
import Desingularization.FunctorialResolution.CanonicalBlowupTower.IdealSheafExtensionality
import Desingularization.FunctorialResolution.CanonicalBlowupTower.IsoLocus
import Desingularization.FunctorialResolution.CanonicalBlowupTower.MaximalPoints
import Desingularization.FunctorialResolution.CanonicalBlowupTower.SpecStalk
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.ExtendedIdealInvariance
import Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.BaseChangeOfStages
import Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.ComposedLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.IsomorphismLoci
import Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.NormalizedBlowupsUnderBaseChange
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.DomainNeighborhoods
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.CompositionAndGluingConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.TruncatedCounts
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.Canonicity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

set_option maxHeartbeats 3000000 in
theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.pair_invariant (hBC : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupLocalBaseChange.{u}) (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hISj : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularIdealCanonical.{u}) (k : Type u) [Field k]
    [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
    (hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤)) (n : ℕ) (mc : ℕ → ℕ)
    (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ))
    (hcl : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsChartChain R W hW w 𝔞 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W) n mc gens par col NC)
    (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (nn : ∀ t, (X t).IdealSheafData)
    (e : ∀ t i, i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc t → (Spec (CommRingCat.of (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par t i)) ⟶ X t))
    (q : ∀ t, X t ⟶ Spec (CommRingCat.of Γ(W.variety.X, ⊤)))
    (hgl : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsGluedChartTower n (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc) gens par (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) X πs nn e q)
    (Nj : Scheme.{u}) (ν : Nj ⟶ (R.tower W).Y j) [IsFinite ν]
    (hνN : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔞))
    (ρ1 : X 1 ⟶ Nj) (hρ1 : ρ1 ≫ ν ≫ (R.tower W).p j ≫ (@Scheme.isoSpec W.variety.X hW).hom = q 1)
    (B : Nj.IdealSheafData) (hBdef : B = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a : Γ(W.variety.X, ⊤) |
        algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a ∈ gens 0 0})).comap (ν ≫ (R.tower W).p j))
    (d : ℕ → ℕ) (t : ℕ) (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) (hy : R.IsGenericUnresolvedPoint Y y) (a b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (ha : a.morphism y = w)
    (hb : b.morphism y = w) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localizedPushforwardIdeal R W w ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d (n - 1)) t).comap (R.localStageMapOfEq a y w ha) =
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localizedPushforwardIdeal R W w ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerPushforwardIdeal X πs ρ1 B nn d (n - 1)) t).comap (R.localStageMapOfEq b y w hb) := by
  have := hW
  obtain ⟨-, -, hn0, -, h𝔞𝔟, -, -, hgens, -, -, -, -, -, -, hag, -⟩ := hcl
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety Y
  have := Y.variety.reduced
  have := W.variety.reduced
  have := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isLocallyNoetherian_spec_stalk y
  have := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isReduced_spec_stalk y
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isProper_toSpecStalk R Y y
  have : IsProper ((R.tower W).p j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R W j
  set 𝔟 : Ideal Γ(W.variety.X, ⊤) := Ideal.span {a : Γ(W.variety.X, ⊤) |
    algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a ∈ gens 0 0} with h𝔟
  have hXb : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ρ1 ≫ ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔟) := by
    have h := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isNormalizedBlowup_comp_iso hgl.1 W.variety.X.isoSpec.symm
    rw [Iso.symm_hom, Iso.symm_inv, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.spec_ideal_comap_isoSpec, ← hρ1] at h
    simpa using h
  have : IsProper ρ1 := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isProper_of_comp_isNormalizedBlowup ρ1 (ν ≫ (R.tower W).p j) hXb
  have hπ : ∀ t, 0 < t → t < n → _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (πs t) (nn t) := fun t h0 ht => (hgl.2.2 t h0 ht).1
  have hXc := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isMaximalPoint_image_of_normalized_chain X πs ρ1 (ν ≫ (R.tower W).p j) n hXb nn hπ
  have hprop : ∀ t, t < n → IsProper (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isProper_towerComposite X πs ρ1 n ‹_› (fun t h0 ht => by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have := (hXc m (by omega)).1
    exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.isProper_of_isNormalizedBlowup (hπ (m + 1) h0 ht))
  have hq : ∀ t, t < n → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t ≫ ν ≫ (R.tower W).p j ≫ W.variety.X.isoSpec.hom = q (t + 1) :=
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite_comp X πs ρ1 _ q n hρ1 (fun t h0 ht => (hgl.2.2 t h0 ht).2.1)
  have sa := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.side_isPullback hBC R a y w ha ν X πs ρ1 nn n _ _ hνN hXb hπ (fun t ht => (hXc t ht).1)
  have sb := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.side_isPullback hBC R b y w hb ν X πs ρ1 nn n _ _ hνN hXb hπ (fun t ht => (hXc t ht).1)
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.flat_composedLocalMap R a y w ha
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.flat_composedLocalMap R b y w hb
  have : Flat (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback ν _).flip ‹_›
  have : Flat (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb)) :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback ν _).flip ‹_›
  have : IsFinite (pullback.snd ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback ν _) ‹IsFinite ν›
  obtain ⟨U, hU, hyU, hUd⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_affine_domain_nbhd Y y
  have : IsAffine U := hU
  have : IsDomain Γ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X, ⊤) :=
    MulEquiv.isDomain _ U.topIso.commRingCatIsoToRingEquiv.toMulEquiv
  have c𝔞 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.comap_canonical_ideal_eq 𝔞 y U hyU a b (h𝔞𝔟 _ inferInstance _ _).1
  have c𝔟 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.comap_canonical_ideal_eq 𝔟 y U hyU a b (h𝔞𝔟 _ inferInstance _ _).2
  have cS := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.comap_canonical_ideal_eq (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) y U hyU a b (by
    rw [hISj k p s j R W _ hW inferInstance (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U a),
      hISj k p s j R W _ hW inferInstance (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U b)])
  obtain ⟨V, hVi, hVm⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.exists_iso_locus_containing_maximal_points R Y y
  have nNb := sb.2.1
  rw [← c𝔞] at nNb
  have nXb := sb.2.2.1
  rw [← c𝔟] at nXb
  obtain ⟨eN, eX, h1, h2⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.normalized_blowups_iso (R.localStageToSpecStalk Y y) V hVm _ _ _ _ sa.2.1 nNb sa.2.2.1 nXb
  have key : ∀ (f : R.localStage Y y ⟶ (R.tower W).Y j) (γ : Spec (Y.variety.X.presheaf.stalk y) ⟶ W.variety.X),
      IsPullback (pullback.fst ν f) (pullback.snd ν f ≫ R.localStageToSpecStalk Y y) (ν ≫ (R.tower W).p j) γ →
      ∀ I : W.variety.X.IdealSheafData, (I.comap (ν ≫ (R.tower W).p j)).comap (pullback.fst ν f) =
        (I.comap γ).comap (pullback.snd ν f ≫ R.localStageToSpecStalk Y y) := by
    intro f γ sq I
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, sq.w]
  have hBB : B.comap (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)) =
      (B.comap (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb))).comap eN.hom := by
    rw [hBdef, key _ _ sa.1, key _ _ sb.1, ← Scheme.IdealSheafData.comap_comp _ eN.hom, reassoc_of% h1, c𝔟]
  have hSS : ((Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (ν ≫ (R.tower W).p j)).comap
      (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)) = (((Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap
        (ν ≫ (R.tower W).p j)).comap (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb))).comap eN.hom := by
    rw [key _ _ sa.1, key _ _ sb.1, ← Scheme.IdealSheafData.comap_comp _ eN.hom, reassoc_of% h1, cS]
  have hXa := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isMaximalPoint_image_of_normalized_chain _ _ _ _ n sa.2.2.1 _ sa.2.2.2
  have hla : ∀ t, 0 < t → t < n → IsLocallyNoetherian (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)) t) ∧
      IsReduced (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)) t) := fun t h0 ht => by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    exact ⟨(hXa m (by omega)).1, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isReduced_of_isNormal (hXa m (by omega)).2.1⟩
  obtain ⟨ℓ, hℓ, hℓflat, hℓunit⟩ : ∃ ℓ : Spec (Y.variety.X.presheaf.stalk y) ⟶ U, ℓ ≫ U.ι = Y.variety.X.fromSpecStalk y ∧
      Flat ℓ ∧ ∀ s : Γ(U, ⊤), s ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U) inferInstance ⟨y, hyU⟩).asIdeal →
        IsUnit (ℓ.appTop.hom s) :=
    ⟨U.fromSpecStalkOfMem y hyU, Scheme.Opens.fromSpecStalkOfMem_ι _ _ _, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.flat_fromSpecStalkOfMem U y hyU,
      fun s hs => _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isUnit_fromSpecStalkOfMem_app_top U y hyU s hs⟩
  have hβ : ∀ c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, (Scheme.ΓSpecIso (CommRingCat.of Γ(W.variety.X, ⊤))).inv ≫
      (U.ι ≫ c.morphism ≫ W.variety.X.isoSpec.hom).appTop = (U.ι ≫ c.morphism).appTop := by
    intro c
    rw [show U.ι ≫ c.morphism ≫ W.variety.X.isoSpec.hom = (U.ι ≫ c.morphism) ≫ W.variety.X.isoSpec.hom by simp, Scheme.Hom.comp_appTop,
      ← Category.assoc, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.gammaSpecIso_inv_comp_isoSpec, Category.id_comp]
  have hnz : ∀ c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, nonZeroDivisors Γ(W.variety.X, ⊤) ≤
      (nonZeroDivisors Γ(U, ⊤)).comap (U.ι ≫ c.morphism).appTop.hom := fun c x hx => by
    have := c.smooth; exact _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.app_top_mem_nonZeroDivisors_of_smooth (U.ι ≫ c.morphism) hx
  let φ₁ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(U, ⊤) :=
    IsLocalization.map (M := nonZeroDivisors Γ(W.variety.X, ⊤)) (FractionRing Γ(U, ⊤)) (U.ι ≫ a.morphism).appTop.hom (hnz a)
  let φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(U, ⊤) :=
    IsLocalization.map (M := nonZeroDivisors Γ(W.variety.X, ⊤)) (FractionRing Γ(U, ⊤)) (U.ι ≫ b.morphism).appTop.hom (hnz b)
  have hφ₁ : ∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ ((U.ι ≫ a.morphism).appTop.hom x) := fun x =>
    IsLocalization.map_eq _ _
  have hφ₂ : ∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ ((U.ι ≫ b.morphism).appTop.hom x) := fun x =>
    IsLocalization.map_eq _ _
  have hagU := hag (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U) inferInstance inferInstance ⟨y, hyU⟩ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.isGenericUnresolvedPoint_restrict hGS R Y U y hyU hy)
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U a) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U b) ha hb φ₁ φ₂ hφ₁ hφ₂
  have hβa : ∀ x ∈ nonZeroDivisors Γ(W.variety.X, ⊤), ((Scheme.ΓSpecIso (CommRingCat.of Γ(W.variety.X, ⊤))).inv ≫
      (U.ι ≫ a.morphism ≫ W.variety.X.isoSpec.hom).appTop).hom x ∈ nonZeroDivisors Γ(U, ⊤) := fun x hx => by
    rw [hβ a]; exact hnz a hx
  have hβb : ∀ x ∈ nonZeroDivisors Γ(W.variety.X, ⊤), ((Scheme.ΓSpecIso (CommRingCat.of Γ(W.variety.X, ⊤))).inv ≫
      (U.ι ≫ b.morphism ≫ W.variety.X.isoSpec.hom).appTop).hom x ∈ nonZeroDivisors Γ(U, ⊤) := fun x hx => by
    rw [hβ b]; exact hnz b hx
  have hφ₁' : ∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (((Scheme.ΓSpecIso (CommRingCat.of Γ(W.variety.X, ⊤))).inv ≫
      (U.ι ≫ a.morphism ≫ W.variety.X.isoSpec.hom).appTop).hom x) := fun x => by rw [hβ a]; exact hφ₁ x
  have hφ₂' : ∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (((Scheme.ΓSpecIso (CommRingCat.of Γ(W.variety.X, ⊤))).inv ≫
      (U.ι ≫ b.morphism ≫ W.variety.X.isoSpec.hom).appTop).hom x) := fun x => by rw [hβ b]; exact hφ₂ x
  have hkey : ∀ (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (hc : c.morphism y = w),
      IsPullback (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc)) (pullback.snd ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc) ≫ R.localStageToSpecStalk Y y)
        (ν ≫ (R.tower W).p j) (Y.variety.X.fromSpecStalk y ≫ c.morphism) → ∀ t, t < n →
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStageMap X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc)) t ≫ q (t + 1) =
        ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc))) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeProj X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc)))
          (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeFirstMap X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc))) t ≫ pullback.snd ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc) ≫
            R.localStageToSpecStalk Y y) ≫ ℓ) ≫ U.ι ≫ c.morphism ≫ W.variety.X.isoSpec.hom := by
    intro c hc sq t ht
    have w1 := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChange_isPullback X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R c y w hc)) t).w
    have w2 := sq.w
    rw [← hq t ht]
    simp only [Category.assoc] at w1 w2 ⊢
    rw [reassoc_of% w1, reassoc_of% w2, reassoc_of% hℓ]
  have hch : ∀ t, t + 1 < n → ∀ e' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)) (t + 1) ≅
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb)) (t + 1),
      e'.hom ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb))) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeProj X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb)))
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeFirstMap X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb))) t ≫ pullback.snd ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb) ≫ R.localStageToSpecStalk Y y =
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha))) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeProj X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)))
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeFirstMap X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha))) t ≫ pullback.snd ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha) ≫ R.localStageToSpecStalk Y y →
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeCenters X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)) nn (t + 1) =
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeCenters X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb)) nn (t + 1)).comap e'.hom := by
    intro t ht e' he'
    have htr : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc (t + 1) = mc (t + 1) := if_pos (by omega)
    have hlev := hgl.2.1 (t + 1) (by omega) (by omega)
    have hst := hgl.2.2 (t + 1) (by omega) ht
    have : ∀ k : {i // i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc (t + 1)}, IsOpenImmersion (e (t + 1) k.1 k.2) := fun k => hlev.1 k.1 k.2
    have hcov : ∀ z : X (t + 1), ∃ (k : {i // i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc (t + 1)}) (z' : _), (e (t + 1) k.1 k.2) z' = z := by
      intro z
      obtain ⟨i, hi, z', hz'⟩ := hlev.2.1 z
      exact ⟨⟨i, hi⟩, z', hz'⟩
    have hA := (hXa t (by omega))
    exact _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.chart_agree (q (t + 1))
      (fun k : {i // i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc (t + 1)} => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par (t + 1) k.1)
      (fun k => e (t + 1) k.1 k.2) hcov (fun k => hlev.2.2 k.1 k.2) (nn (t + 1))
      (fun k => {g | g ∈ gens (t + 1) k.1})
      (fun k g hg => ((hgens (t + 1) ht k.1 (htr ▸ k.2)).2 g hg).1)
      (fun k => hst.2.2.1 k.1 k.2) _ _ _ _ e' _ (hkey a ha sa.1 t (by omega))
      (by
        rw [hkey b hb sb.1 t (by omega)]
        simp only [Category.assoc] at he' ⊢
        rw [reassoc_of% he'])
      (fun z x hx => by
        have := (hA.2.1 z).1
        exact _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.mem_nonZeroDivisors_stalk_of_isMaximalPoint (Z := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.baseChangeStage X πs ρ1 (pullback.fst ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)) (t + 1)) _
          (fun z hz => _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_flat ℓ (hA.2.2 z hz)) z x hx)
      hβa hβb φ₁ φ₂ hφ₁' hφ₂' _
      (fun s hs z => by
        rw [Scheme.Hom.comp_appTop, Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply]
        exact (hℓunit s hs).map _)
      (fun k k' => hagU (t + 1) ht k.1 (htr ▸ k.2) k'.1 (htr ▸ k'.2))
  obtain ⟨-, -, hK⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.towerPushforwardIdeal_congr_iso _ _ _ _ _ _ _ _ _ _ _ _ n eN (by rw [reassoc_of% h1]) hBB eX h2 hla sa.2.2.2
    sb.2.2.2 hch (n - 1) (by omega)
  have hqc : ∀ t, t < n - 1 → QuasiCompact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t) ∧ QuasiSeparated (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ1 t) :=
    fun t ht => by have := hprop t (by omega); exact ⟨inferInstance, inferInstance⟩
  rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.localizedPushforwardIdeal_eq, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
  change ((_ : Nj.IdealSheafData).map ν).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha) =
    ((_ : Nj.IdealSheafData).map ν).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb)
  rw [_root_.Desingularization.FunctorialResolution.NormalizedTower.map_comap_of_flat (IsPullback.of_hasPullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R a y w ha)),
    _root_.Desingularization.FunctorialResolution.NormalizedTower.map_comap_of_flat (IsPullback.of_hasPullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.composedLocalMap R b y w hb)), _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.towerPushforwardIdeal_comap_flat X πs ρ1 _ B nn d (n - 1) hqc, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.towerPushforwardIdeal_comap_flat X πs ρ1 _ B nn d (n - 1) hqc, hSS, hK d,
    ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, ← h1, _root_.Desingularization.FunctorialResolution.NormalizedTower.map_comap_of_iso]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.canonical_of_ingredients (hBC : _root_.Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupLocalBaseChange.{u}) (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hISj : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularIdealCanonical.{u}) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.PushforwardIdealInvariant.{u} := by
  intro k _ _ p _ _ s j R W hW _ w 𝔞 n mc gens par col NC hcl X πs nn e q hgl Nj ν hfin _ hνN ρ1 hρ1 d t
    Y y hy a b ha hb
  have := hfin
  exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.pair_invariant hBC hGS hISj k p s j R W hW w 𝔞 n mc gens par col NC hcl X πs nn e q hgl Nj ν hνN ρ1 hρ1 _ rfl d
    t Y y hy a b ha hb

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.canonical : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.PushforwardIdealInvariant.{u} :=
  _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.canonical_of_ingredients _root_.Desingularization.FunctorialResolution.local_base_change _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff)

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalBlowupTower.Canonicity
