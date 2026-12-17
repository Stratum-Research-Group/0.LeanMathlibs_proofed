import Desingularization.FunctorialResolution.CanonicalBlowupTower.MaximalPoints
import Desingularization.FunctorialResolution.CanonicalBlowupTower.SpecStalk
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.ExtendedIdealInvariance
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.AffineRestriction
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.BlowupProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.DomainNeighborhoods
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.LocalStages
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.GenericOfAdmissible
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExceptionalColorsInvariant
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst_comp (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}} (ν : Nj ⟶ (R.tower W).Y j)
    (σ : Z ⟶ Nj) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w := by
  have h1 : pullback.fst σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ σ = pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν := pullback.condition
  have h2 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν ≫ ν = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w := pullback.condition
  have h3 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w ≫ (R.tower W).p j = R.localStageToSpecStalk W w ≫ W.variety.X.fromSpecStalk w := pullback.condition
  show pullback.fst σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ σ ≫ ν ≫ (R.tower W).p j =
    (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) ≫ R.localStageToSpecStalk W w ≫ W.variety.X.fromSpecStalk w
  rw [reassoc_of% h1, reassoc_of% h2, h3, Category.assoc]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.gammaSpecIso_inv_comp_app_top_isoSpec {X V : Scheme.{u}} [IsAffine V] (f : X ⟶ V) :
    (Scheme.ΓSpecIso (CommRingCat.of Γ(V, ⊤))).inv ≫ (f ≫ V.isoSpec.hom).appTop = f.appTop := by
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.gammaSpecIso_inv_comp_isoSpec, Category.id_comp]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptional_colors_invariant_of_chart_cover (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X) (m : ℕ)
    (Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ)) {Nj Z : Scheme.{u}}
    (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z))
    (hopen : ∀ i (hi : i < m), IsOpenImmersion (e i hi))
    (hcov : ∀ z : Z, ∃ i, ∃ hi : i < m, z ∈ Set.range (e i hi).base)
    (hover : ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ (@Scheme.isoSpec W.variety.X hW).inv)
    (hcol : ∀ i < m, ∀ c ∈ NC, ∀ g ∈ col i c, g ∈ Cn i)
    (hcan : ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
      ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
      ∀ (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
        (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
        (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
        ∀ i < m, ∀ i' < m, ∀ c ∈ NC, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
          ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (Cn i : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
            φ₂ '' (Cn i' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₁ '' {g | g ∈ col i c})).restrictScalars Γ(Y.variety.X, ⊤))
          ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (Cn i : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
            φ₂ '' (Cn i' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₂ '' {g | g ∈ col i' c})).restrictScalars
              Γ(Y.variety.X, ⊤)))
    (J : (R.localStage W w).IdealSheafData) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ) J) (hinv : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w J)
    (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) (hy : R.IsGenericUnresolvedPoint Y y) (a b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (ha : a.morphism y = w) (hb : b.morphism y = w)
    (T : Scheme.{u}) (g : T ⟶ R.localStage Y y)
    (hga : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap (g ≫ R.localStageMapOfEq a y w ha)))
    (hgb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap (g ≫ R.localStageMapOfEq b y w hb)))
    (ψa ψb : T ⟶ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (hψa : ψa ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ = g ≫ R.localStageMapOfEq a y w ha)
    (hψb : ψb ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ = g ≫ R.localStageMapOfEq b y w hb) (c : ℕ) :
    ψa ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalLocal R W w ν σ m Cn col NC e c = ψb ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalLocal R W w ν σ m Cn col NC e c := by
  have := hW
  have := hopen
  rcases isEmpty_or_nonempty T with hT | hT
  · ext t; exact (IsEmpty.false t).elim
  obtain ⟨t₀⟩ := hT
  set L := R.localStageMapOfEq a y w ha
  set J' := J.comap L with hJ'
  have hJ'b : J.comap (R.localStageMapOfEq b y w hb) = J' := (hinv Y y hy a b ha hb).symm
  have : Nonempty (R.localStage Y y) := ⟨g t₀⟩
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.isIntegral_localStage R Y y
  have := R.isLocallyNoetherian_localScheme Y y
  have hsupp : (J'.support : Set (R.localStage Y y)) ≠ Set.univ := by
    obtain ⟨t', ht'⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_not_mem_support_of_isLocallyPrincipal _ hga t₀
    intro hu
    apply ht'
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.support_comap]
    show g t' ∈ (J'.support : Set (R.localStage Y y))
    rw [hu]; trivial
  obtain ⟨hBint, hBln, hBmax⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.blowup_integral_noetherian_maximal_points J' hsupp
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.Blowup.blowup.proj J') J' := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.isBlowupAlong_of_isBlowup (_root_.Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj J')
  set π' := _root_.Desingularization.Blowup.blowup.proj J'
  have hCa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap (π' ≫ L)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact hB.1
  have hCb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap (π' ≫ R.localStageMapOfEq b y w hb)) := by
    rw [Scheme.IdealSheafData.comap_comp, hJ'b]; exact hB.1
  obtain ⟨αa, hαa⟩ := (hJ.2 _ _ hCa).exists
  obtain ⟨αb, hαb⟩ := (hJ.2 _ _ hCb).exists
  have hCg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J'.comap g) := by
    rw [hJ', ← Scheme.IdealSheafData.comap_comp]; exact hga
  obtain ⟨h, hh⟩ := (hB.2 T g hCg).exists
  have eA : ψa = h ≫ αa := (hJ.2 T _ hga).unique hψa (by rw [Category.assoc, hαa, reassoc_of% hh])
  have eB : ψb = h ≫ αb := (hJ.2 T _ hgb).unique hψb (by rw [Category.assoc, hαb, reassoc_of% hh])
  obtain ⟨U, hUa, hyU, hUd⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_affine_domain_nbhd Y y
  have : IsAffine U := hUa
  have := Y.variety.reduced
  have := Y.variety.lft
  have : IsLocallyNoetherian Y.variety.X := LocallyOfFiniteType.isLocallyNoetherian Y.variety.s
  let a' := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U a
  let b' := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U b
  have ha' : a'.morphism ⟨y, hyU⟩ = w := ha
  have hb' : b'.morphism ⟨y, hyU⟩ = w := hb
  have hY'd : IsDomain Γ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.isDomain_restrict Y U
  have hgen := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.isGenericUnresolvedPoint_restrict R Y U y hyU hy
  have : Smooth a'.morphism := a'.smooth
  have : Smooth b'.morphism := b'.smooth
  have hMa : nonZeroDivisors Γ(W.variety.X, ⊤) ≤
      (nonZeroDivisors Γ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X, ⊤)).comap a'.morphism.appTop.hom :=
    fun x hx => _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.app_top_mem_nonZeroDivisors_of_smooth a'.morphism hx
  have hMb : nonZeroDivisors Γ(W.variety.X, ⊤) ≤
      (nonZeroDivisors Γ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X, ⊤)).comap b'.morphism.appTop.hom :=
    fun x hx => _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.app_top_mem_nonZeroDivisors_of_smooth b'.morphism hx
  let φ₁ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X, ⊤) :=
    IsLocalization.map _ a'.morphism.appTop.hom hMa
  let φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X, ⊤) :=
    IsLocalization.map _ b'.morphism.appTop.hom hMb
  have hφ₁ : ∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (a'.morphism.appTop.hom x) := fun x => IsLocalization.map_eq _ _
  have hφ₂ : ∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b'.morphism.appTop.hom x) := fun x => IsLocalization.map_eq _ _
  have hag := hcan (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U) inferInstance hY'd ⟨y, hyU⟩ hgen a' b' ha' hb' φ₁ φ₂ hφ₁ hφ₂
  obtain ⟨G, hGd, hGi⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_dense_iso_locus R Y
  let u : _root_.Desingularization.Blowup.blowup J' ⟶ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X := π' ≫ R.localStageToSpecStalk Y y ≫ U.fromSpecStalkOfMem y hyU
  have eY : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R Y y = R.localStageToSpecStalk Y y ≫ U.fromSpecStalkOfMem y hyU ≫ U.ι := by
    rw [Scheme.Opens.fromSpecStalkOfMem_ι]
  have hmax : ∀ z, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint z → _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint (u z) := by
    intro z hz x' hx'
    have h1 := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.maximal_point_image_mem R Y y G hGd (π' z) (hBmax z hz)).2
    have e1 : U.ι (u z) = Y.variety.X.fromSpecStalk y (R.localStageToSpecStalk Y y (π' z)) := by
      show U.ι (U.fromSpecStalkOfMem y hyU (R.localStageToSpecStalk Y y (π' z))) = _
      rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι]
    have h2 := h1 (U.ι x') (e1 ▸ hx'.map U.ι.continuous)
    exact U.ι.isOpenEmbedding.injective (h2.trans e1.symm)
  have : IsReduced (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.reduced
  have := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.lft
  have : IsLocallyNoetherian (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X :=
    LocallyOfFiniteType.isLocallyNoetherian (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.s
  have hnzd : ∀ z : _root_.Desingularization.Blowup.blowup J', ∀ t ∈ nonZeroDivisors Γ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X, ⊤),
      (u.appTop ≫ (_root_.Desingularization.Blowup.blowup J').presheaf.germ ⊤ z trivial).hom t ∈
        nonZeroDivisors ((_root_.Desingularization.Blowup.blowup J').presheaf.stalk z) :=
    fun z t ht => _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.mem_nonZeroDivisors_stalk_of_isMaximalPoint u hmax z t ht
  have hunit : ∀ s' ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U) inferInstance ⟨y, hyU⟩).asIdeal,
      ∀ z : _root_.Desingularization.Blowup.blowup J', IsUnit ((u.appTop ≫ (_root_.Desingularization.Blowup.blowup J').presheaf.germ ⊤ z trivial).hom s') := by
    intro s' hs z
    have := _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isUnit_fromSpecStalkOfMem_app_top U y hyU s' hs
    have h2 : IsUnit (((_root_.Desingularization.Blowup.blowup J').presheaf.germ ⊤ z trivial).hom (π'.appTop.hom
        ((R.localStageToSpecStalk Y y).appTop.hom ((U.fromSpecStalkOfMem y hyU).appTop.hom s')))) := ((this.map _).map _).map _
    exact h2
  have he : ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j ≫ W.variety.X.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) := by
    intro i hi
    rw [show e i hi ≫ σ ≫ ν ≫ (R.tower W).p j ≫ W.variety.X.isoSpec.hom =
      (e i hi ≫ σ ≫ ν ≫ (R.tower W).p j) ≫ W.variety.X.isoSpec.hom by simp only [Category.assoc], hover i hi,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hside : ∀ (d : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (hd : d.morphism y = w) (α : _root_.Desingularization.Blowup.blowup J' ⟶ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ),
      α ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ = π' ≫ R.localStageMapOfEq d y w hd →
      (α ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ) ≫ σ ≫ ν ≫ (R.tower W).p j ≫ W.variety.X.isoSpec.hom =
        u ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U d).morphism ≫ W.variety.X.isoSpec.hom := by
    intro d hd α hα
    have e1 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst_comp R W w ν σ
    have e2 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.localStageMapOfEq_comp_toVariety R d y w hd
    calc (α ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ) ≫ σ ≫ ν ≫ (R.tower W).p j ≫ W.variety.X.isoSpec.hom
        = α ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j) ≫ W.variety.X.isoSpec.hom := by simp only [Category.assoc]
      _ = ((α ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w) ≫ W.variety.X.isoSpec.hom := by rw [e1]; simp only [Category.assoc]
      _ = π' ≫ (R.localStageMapOfEq d y w hd ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R W w) ≫ W.variety.X.isoSpec.hom := by rw [hα]; simp only [Category.assoc]
      _ = π' ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageToVariety R Y y ≫ d.morphism) ≫ W.variety.X.isoSpec.hom := by rw [e2]
      _ = u ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U d).morphism ≫ W.variety.X.isoSpec.hom := by
        rw [eY]; simp only [u, Category.assoc]; rfl
  have key := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.preimage_exceptionalOnCharts_eq m Cn col NC e hcov (σ ≫ ν ≫ (R.tower W).p j ≫ W.variety.X.isoSpec.hom) he hcol
    (a'.morphism ≫ W.variety.X.isoSpec.hom) (b'.morphism ≫ W.variety.X.isoSpec.hom) (αa ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ) (αb ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ) u
    (hside a ha αa hαa) (hside b hb αb hαb) hnzd
    (fun x hx => by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.gammaSpecIso_inv_comp_app_top_isoSpec]; exact _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.app_top_mem_nonZeroDivisors_of_smooth a'.morphism hx)
    (fun x hx => by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.gammaSpecIso_inv_comp_app_top_isoSpec]; exact _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.app_top_mem_nonZeroDivisors_of_smooth b'.morphism hx)
    φ₁ φ₂ (fun x => by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.gammaSpecIso_inv_comp_app_top_isoSpec]; exact hφ₁ x) (fun x => by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.gammaSpecIso_inv_comp_app_top_isoSpec]; exact hφ₂ x)
    _ hunit hag c
  rw [eA, eB]
  ext t
  exact Set.ext_iff.mp key (h t)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptional_colors_invariant : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExceptionalColorsInvariant.{u} := by
  intro k _ _ p _ _ s j R W hW _ w 𝔞 n mc gens par col NC hcl Nj Z ν σ K2 KK₀ n' c0 e hSt J hJ _ hinv Y y hy a b
    ha hb T g hga hgb c
  have hcol := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcan := hcl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptional_colors_invariant_of_chart_cover R W hW w (mc n) _ col NC ν σ e
    hSt.2.2.2.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2.2.2.2.2 hcol
    (fun Y' hY' hYd y' hy' b₁ b₂ h₁ h₂ φ₁ φ₂ hφ₁ hφ₂ => hcan Y' hY' hYd y' hy' b₁ b₂ h₁ h₂ φ₁ φ₂ hφ₁ hφ₂)
    J hJ hinv Y y hy a b ha hb T g hga hgb _ _ (Classical.choose_spec (hJ.2 T _ hga).exists)
    (Classical.choose_spec (hJ.2 T _ hgb).exists) c

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExceptionalColorsInvariant
