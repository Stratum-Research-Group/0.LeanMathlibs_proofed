import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapUniqueness
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.FiniteLifts
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GenericPointsAndLifts
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GoodOpensOfSubalgebras
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ColumnIdeals.ColumnCuts
universe u

section

open AlgebraicGeometry CategoryTheory

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ColumnIdealCharacterization : Prop :=
  ∀ (k : Type u) [Field k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_ : IsAffine W.variety.X)
    [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ)
    (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡 →
    ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), IsIntegrallyClosed C →
    ∀ (t : FractionRing Γ(W.variety.X, ⊤)) (ht : t ∈ C), t ≠ 0 →
      Submodule.span C (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) '' (𝔞 : Set Γ(W.variety.X, ⊤))) =
        Submodule.span C {t} →
    ∀ (D : Fin r) (Q : Ideal C) [Q.IsPrime],
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C (cidx D) ≤ Q ↔
        ∀ x : C, x * ⟨t, ht⟩ ^ d ∈ (𝔡 D).map (algebraMap Γ(W.variety.X, ⊤) C) → x ∈ Q)

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)

set_option maxHeartbeats 800000 in
private theorem exists_section_through_normalization (hX : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (N : Scheme.{u}) (ν : N ⟶ (R.tower W).Y j) (U : ((R.tower W).Y j).Opens) (hUd : Dense (U : Set ((R.tower W).Y j)))
    (hUiso : IsIso (ν ∣_ U)) (hnbl : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔞))
    (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞 C) :
    ∃ σ : Spec (CommRingCat.of C) ⟶ N,
      (σ ≫ ν) ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) := by
  obtain ⟨B, b, ν', hbl, hfac, hν'fin, -, -⟩ := hnbl
  obtain ⟨G, hiso, hdense, -, hgen⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_good_open R W hX
  obtain ⟨hic, t, htC, ht0, hspan⟩ := hC
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  have hI := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.map_eq_span_singleton_of_span_eq 𝔞 C t htC hspan
  let g : Spec (CommRingCat.of C) ⟶ W.variety.X :=
    Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ inv W.variety.X.toSpecΓ
  have hg : g ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
    simp [g]
  have ht0' : (⟨t, htC⟩ : C) ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
  have hE := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isLocallyPrincipal_comap_of_map_eq_span C g 𝔞 ⟨t, htC⟩ (mem_nonZeroDivisors_of_ne_zero ht0')
    (by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.gammaSpecIso_comp_app_top_eq C _ g hg]; exact hI)
  obtain ⟨h, hh, -⟩ := hbl.2 _ g hE
  let ι := Spec.map (CommRingCat.ofHom (algebraMap C K))
  let gK := ι ≫ g
  have hgK : gK ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap A K)) := by
    rw [Category.assoc, hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hIK : Ideal.map (algebraMap A K) 𝔞 = Ideal.span {t} := by
    rw [IsScalarTower.algebraMap_eq A C K, ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton]
    rfl
  have hEK := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isLocallyPrincipal_comap_of_map_eq_span K gK 𝔞 t (mem_nonZeroDivisors_of_ne_zero ht0)
    (by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.gammaSpecIso_comp_app_top_eq K _ gK hgK]; exact hIK)
  obtain ⟨a, ha, harange⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_lift_of_isIso_restrict ((R.tower W).p j) G gK (hgen gK hgK)
  have hgenY : ∀ (pt : Spec (CommRingCat.of K)) (z : (R.tower W).Y j), a pt ⤳ z := by
    intro pt
    apply _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.specializes_of_dense hdense
    intro z hz
    have hz' : z ∈ Set.range ⇑((R.tower W).p j ⁻¹ᵁ G).ι := by rw [Scheme.Opens.range_ι]; exact hz
    obtain ⟨z', rfl⟩ := hz'
    have ha' : a pt ∈ Set.range ⇑((R.tower W).p j ⁻¹ᵁ G).ι := by
      rw [Scheme.Opens.range_ι]; exact harange ⟨pt, rfl⟩
    obtain ⟨a', ha'⟩ := ha'
    rw [← ha']
    apply Specializes.map _ ((R.tower W).p j ⁻¹ᵁ G).ι.continuous
    apply (((R.tower W).p j ∣_ G).isOpenEmbedding.isInducing.specializes_iff).mp
    apply (G.ι.isOpenEmbedding.isInducing.specializes_iff).mp
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, ha', ← Scheme.Hom.comp_apply, ha]
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.generic_point_specializes gK hgK pt _
  have haU : Set.range ⇑a ⊆ U := by
    rintro _ ⟨pt, rfl⟩
    have : Nonempty ((R.tower W).Y j) := ⟨a pt⟩
    obtain ⟨u, hu⟩ := hUd.nonempty
    exact (hgenY pt u).mem_open U.isOpen hu
  obtain ⟨σ₀, hσ₀, -⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_lift_of_isIso_restrict ν U a haU
  have hσ : σ₀ ≫ ν' = ι ≫ h := by
    obtain ⟨h', -, huniq⟩ := hbl.2 _ gK hEK
    rw [huniq (σ₀ ≫ ν') (by show (σ₀ ≫ ν') ≫ b = gK; rw [Category.assoc, hfac, ← Category.assoc, hσ₀, ha]),
      huniq (ι ≫ h) (by show (ι ≫ h) ≫ b = gK; rw [Category.assoc, hh])]
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isFractionRing_subalgebra A C
  have : IsIntegrallyClosed C := hic
  obtain ⟨s, hs⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_lift_of_finite_of_integrallyClosed ν' C K h σ₀ hσ
  refine ⟨s, ?_⟩
  rw [Category.assoc, ← Category.assoc ν, ← hfac, Category.assoc, ← Category.assoc s, hs,
    ← Category.assoc h, hh, hg]

private theorem mem_iff_mul_pow_mem {C : Type u} [CommRing C] [IsDomain C] {𝔡 J : Ideal C} {t : C} (ht : t ≠ 0) (d : ℕ)
    (h : 𝔡 = Ideal.span {t} ^ d * J) (x : C) : x ∈ J ↔ x * t ^ d ∈ 𝔡 := by
  rw [h, Ideal.span_singleton_pow]
  constructor
  · intro hx
    rw [mul_comm x]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hx
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Ideal.mem_span_singleton_mul.1 hx
    have : y = x := by
      have h2 : t ^ d * y = t ^ d * x := by rw [hyx, mul_comm]
      exact mul_left_cancel₀ (pow_ne_zero d ht) h2
    exact this ▸ hy

private theorem iso_inv_hom_apply {X Y : CommRingCat.{u}} (i : X ≅ Y) (y : X) : i.inv.hom (i.hom.hom y) = y := by
  have := congrArg (fun f : X ⟶ X => f.hom y) i.hom_inv_id
  simpa using this

private theorem iso_hom_inv_apply {X Y : CommRingCat.{u}} (i : X ≅ Y) (y : Y) : i.hom.hom (i.inv.hom y) = y := by
  have := congrArg (fun f : Y ⟶ Y => f.hom y) i.inv_hom_id
  simpa using this

private theorem idealSheafOfGlobalIdeal_pow {X : Scheme.{u}} [IsAffine X] (I : Ideal Γ(X, ⊤)) (n : ℕ) :
    (Scheme.IdealSheafData.ofIdealTop I) ^ n = Scheme.IdealSheafData.ofIdealTop (I ^ n) := by
  apply (Scheme.IdealSheafData.equivOfIsAffine (X := X)).injective
  rw [map_pow]
  show ((Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top X⟩) ^ n =
    (Scheme.IdealSheafData.ofIdealTop (I ^ n)).ideal ⟨⊤, isAffineOpen_top X⟩
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top, _root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top]

set_option maxHeartbeats 800000 in
private theorem columnIdeal_le_iff_of_pushed (hX : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ}
    (cidx : Fin r ↪ ℕ) (d : ℕ) (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)) (hP : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡)
    (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (hic : IsIntegrallyClosed C)
    (t : FractionRing Γ(W.variety.X, ⊤)) (ht : t ∈ C) (ht0 : t ≠ 0)
    (hspan : Submodule.span C (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) '' (𝔞 : Set Γ(W.variety.X, ⊤))) =
      Submodule.span C {t})
    (D : Fin r) (Q : Ideal C) [hQ : Q.IsPrime] :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C (cidx D) ≤ Q ↔
      ∀ x : C, x * ⟨t, ht⟩ ^ d ∈ (𝔡 D).map (algebraMap Γ(W.variety.X, ⊤) C) → x ∈ Q := by
  obtain ⟨N, ν, -, -, ⟨U, hUd, hUiso, -⟩, hnbl, hcol⟩ := hP
  obtain ⟨σ, hσ⟩ := exists_section_through_normalization R W hX 𝔞 N ν U hUd hUiso hnbl C ⟨hic, t, ht, ht0, hspan⟩
  have hex : ∃ φ : Spec (CommRingCat.of C) ⟶ (R.tower W).Y j,
      φ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) := ⟨_, hσ⟩
  have huniq : Classical.choose hex = σ ≫ ν := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.chartMap_unique R W hX C _ _ (Classical.choose_spec hex) hσ
  have hB : IsClosed ((R.tower W).B j (cidx D)) := by
    obtain ⟨_G, _hG, _h0, hall⟩ := R.tower_admissible W
    exact (hall j).2.2.2.2.2.2.2.1 (cidx D)
  have hZ : IsClosed (⇑(Classical.choose hex) ⁻¹' (R.tower W).B j (cidx D)) :=
    hB.preimage (Classical.choose hex).continuous
  let pt : Spec (CommRingCat.of C) := ⟨Q, hQ⟩
  have e1 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C (cidx D) ≤ Q ↔ pt ∈ ⇑(Classical.choose hex) ⁻¹' (R.tower W).B j (cidx D) := by
    show _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C (cidx D) ≤ (⟨Q, hQ⟩ : PrimeSpectrum C).asIdeal ↔ _
    simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal, dif_pos hex]
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.vanishingIdeal_le_iff_mem hZ ⟨Q, hQ⟩
  let ID := _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (⇑ν ⁻¹' (R.tower W).B j (cidx D))
  have hνB : IsClosed (⇑ν ⁻¹' (R.tower W).B j (cidx D)) := hB.preimage ν.continuous
  have e2 : pt ∈ ⇑(Classical.choose hex) ⁻¹' (R.tower W).B j (cidx D) ↔ pt ∈ (ID.comap σ).support := by
    rw [huniq, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap]
    show σ pt ∈ ⇑ν ⁻¹' (R.tower W).B j (cidx D) ↔ σ pt ∈ ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure (⇑ν ⁻¹' (R.tower W).B j (cidx D)), isClosed_closure⟩).support : Set N)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    show _ ↔ σ pt ∈ closure (⇑ν ⁻¹' (R.tower W).B j (cidx D))
    rw [hνB.closure_eq]
  let g : Spec (CommRingCat.of C) ⟶ W.variety.X := σ ≫ ν ≫ (R.tower W).p j
  have hg : g ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) := by
    rw [← hσ]; simp only [g, Category.assoc]
  let φ := g.appTop.hom
  let J := (ID.comap σ).ideal ⟨⊤, isAffineOpen_top _⟩
  have hJeq : ID.comap σ = Scheme.IdealSheafData.ofIdealTop J :=
    ((Scheme.IdealSheafData.equivOfIsAffine (X := Spec (CommRingCat.of C))).symm_apply_apply _).symm
  have hpull := congrArg (fun I => Scheme.IdealSheafData.comap I σ) (hcol D)
  simp only at hpull
  have h1 : ((Scheme.IdealSheafData.ofIdealTop (𝔡 D)).comap (ν ≫ (R.tower W).p j)).comap σ =
      Scheme.IdealSheafData.ofIdealTop ((𝔡 D).map φ) := by
    rw [← Scheme.IdealSheafData.comap_comp (Scheme.IdealSheafData.ofIdealTop (𝔡 D)) σ (ν ≫ (R.tower W).p j)]
    exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop (𝔡 D) g
  have h2 : ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.tower W).p j)).comap σ =
      Scheme.IdealSheafData.ofIdealTop (𝔞.map φ) := by
    rw [← Scheme.IdealSheafData.comap_comp (Scheme.IdealSheafData.ofIdealTop 𝔞) σ (ν ≫ (R.tower W).p j)]
    exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop 𝔞 g
  have key : (((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.tower W).p j)) ^ d * ID).comap σ =
      Scheme.IdealSheafData.ofIdealTop ((𝔞.map φ) ^ d * J) :=
    ((_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _ ID σ).trans (congrArg₂ (· * ·)
      ((_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _ σ d).trans (congrArg (· ^ d) h2)) hJeq)).trans
      ((congrArg (· * Scheme.IdealSheafData.ofIdealTop J) (idealSheafOfGlobalIdeal_pow (𝔞.map φ) d)).trans
        (_root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_mul _ _).symm)
  have hE : Scheme.IdealSheafData.ofIdealTop ((𝔡 D).map φ) = Scheme.IdealSheafData.ofIdealTop ((𝔞.map φ) ^ d * J) :=
    h1.symm.trans (hpull.trans key)
  have heq : (𝔡 D).map φ = (𝔞.map φ) ^ d * J := by
    have := congrArg (fun I => Scheme.IdealSheafData.ideal I ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of C))⟩) hE
    simp only [_root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top] at this
    exact this
  let eR : Γ(Spec (CommRingCat.of C), ⊤) →+* C := (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom
  have he : eR.comp φ = algebraMap Γ(W.variety.X, ⊤) C := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.gammaSpecIso_comp_app_top_eq C (algebraMap Γ(W.variety.X, ⊤) C) g hg
  have hmap : ∀ I : Ideal Γ(W.variety.X, ⊤), (I.map φ).map eR = I.map (algebraMap Γ(W.variety.X, ⊤) C) := fun I => by
    rw [Ideal.map_map, he]
  have hI := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.map_eq_span_singleton_of_span_eq 𝔞 C t ht hspan
  have heqC : (𝔡 D).map (algebraMap Γ(W.variety.X, ⊤) C) = Ideal.span {(⟨t, ht⟩ : C)} ^ d * J.map eR := by
    refine (hmap (𝔡 D)).symm.trans ((congrArg (Ideal.map eR) heq).trans ((Ideal.map_mul eR _ _).trans ?_))
    refine congrArg (· * J.map eR) ?_
    rw [Ideal.map_pow, hmap 𝔞, hI]
  have ht0' : (⟨t, ht⟩ : C) ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
  have e3 : pt ∈ (ID.comap σ).support ↔ J.map eR ≤ Q := by
    have hs : ((Scheme.IdealSheafData.ofIdealTop J).support : Set (Spec (CommRingCat.of C))) =
        PrimeSpectrum.zeroLocus ((Scheme.ΓSpecIso (CommRingCat.of C)).inv ⁻¹' (J : Set _)) :=
      (Scheme.IdealSheafData.coe_support_ofIdealTop J).trans (Spec_zeroLocus _)
    have h0 : pt ∈ (ID.comap σ).support ↔ pt ∈ (Scheme.IdealSheafData.ofIdealTop J).support := hJeq ▸ Iff.rfl
    refine h0.trans ((Set.ext_iff.1 hs pt).trans ((PrimeSpectrum.mem_zeroLocus _ _).trans ?_))
    constructor
    · intro h
      refine Ideal.map_le_iff_le_comap.2 fun y hy => ?_
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom (eR y) ∈ J :=
        (congrArg (· ∈ J) (iso_inv_hom_apply (Scheme.ΓSpecIso (CommRingCat.of C)) y)).mpr hy
      exact h h1
    · intro h x hx
      have h1 : eR ((Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom x) ∈ J.map eR := Ideal.mem_map_of_mem eR hx
      exact h ((congrArg (· ∈ J.map eR) (iso_hom_inv_apply (Scheme.ΓSpecIso (CommRingCat.of C)) x)).mp h1)
  rw [e1, e2, e3]
  constructor
  · intro hle x hx
    exact hle ((mem_iff_mul_pow_mem ht0' d heqC x).2 hx)
  · intro hall x hx
    exact hall x ((mem_iff_mul_pow_mem ht0' d heqC x).1 hx)

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.columnIdeal_le_iff : _root_.Desingularization.FunctorialResolution.LaurentCharts.ColumnIdealCharacterization.{u} := fun _k _ _s _j R W hX _ 𝔞 _r cidx d 𝔡 hP C hic t ht ht0 hspan D Q _ =>
  columnIdeal_le_iff_of_pushed R W hX 𝔞 cidx d 𝔡 hP C hic t ht ht0 hspan D Q

end

end Desingularization.FunctorialResolution.LaurentCharts.ColumnIdeals.ColumnCuts
