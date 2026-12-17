import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapUniqueness
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.FiniteLifts
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GenericPointsAndLifts
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.GoodOpensOfSubalgebras
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.PushedIdealDivisibility.Normality.PushedIdealDivisibility
universe u

section

open AlgebraicGeometry CategoryTheory

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)

set_option maxHeartbeats 800000 in
private theorem exists_section_of_normalization (hX : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤))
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

private theorem idealSheafOfGlobalIdeal_pow {X : Scheme.{u}} [IsAffine X] (I : Ideal Γ(X, ⊤)) (n : ℕ) :
    (Scheme.IdealSheafData.ofIdealTop I) ^ n = Scheme.IdealSheafData.ofIdealTop (I ^ n) := by
  apply (Scheme.IdealSheafData.equivOfIsAffine (X := X)).injective
  rw [map_pow]
  show ((Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top X⟩) ^ n =
    (Scheme.IdealSheafData.ofIdealTop (I ^ n)).ideal ⟨⊤, isAffineOpen_top X⟩
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top, _root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top]

set_option maxHeartbeats 800000 in
private theorem mul_inv_pow_mem_of_pushed_of_isIntegrallyClosed (hX : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ}
    (cidx : Fin r ↪ ℕ) (d : ℕ) (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)) (hP : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡)
    (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (hic : IsIntegrallyClosed C)
    (t : FractionRing Γ(W.variety.X, ⊤)) (ht : t ∈ C) (ht0 : t ≠ 0)
    (hspan : Submodule.span C (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) '' (𝔞 : Set Γ(W.variety.X, ⊤))) =
      Submodule.span C {t})
    (D : Fin r) : ∀ δ ∈ 𝔡 D, algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) δ * (t ^ d)⁻¹ ∈ C := by
  obtain ⟨N, ν, -, -, ⟨U, hUd, hUiso, -⟩, hnbl, hcol⟩ := hP
  obtain ⟨σ, hσ⟩ := exists_section_of_normalization R W hX 𝔞 N ν U hUd hUiso hnbl C ⟨hic, t, ht, ht0, hspan⟩
  let ID := _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (⇑ν ⁻¹' (R.tower W).B j (cidx D))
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
  have hE : Scheme.IdealSheafData.ofIdealTop ((𝔡 D).map φ) =
      Scheme.IdealSheafData.ofIdealTop ((𝔞.map φ) ^ d * J) :=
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
  intro δ hδ
  have hm : algebraMap Γ(W.variety.X, ⊤) C δ ∈ Ideal.span {(⟨t, ht⟩ : C)} ^ d * J.map eR := by
    rw [← heqC]; exact Ideal.mem_map_of_mem _ hδ
  have hle : Ideal.span {(⟨t, ht⟩ : C)} ^ d * J.map eR ≤ Ideal.span {(⟨t, ht⟩ : C) ^ d} :=
    Ideal.mul_le_left.trans (Ideal.span_singleton_pow (⟨t, ht⟩ : C) d).le
  have hm' : algebraMap Γ(W.variety.X, ⊤) C δ ∈ Ideal.span {(⟨t, ht⟩ : C) ^ d} := hle hm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm'
  have hcK : (c : FractionRing Γ(W.variety.X, ⊤)) * t ^ d = algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) δ := by
    have := congrArg (fun z : C => (z : FractionRing Γ(W.variety.X, ⊤))) hc
    simpa using this
  rw [← hcK, mul_assoc, mul_inv_cancel₀ (pow_ne_zero d ht0), mul_one]
  exact c.2

private theorem isIntegrallyClosed_of_forall_isIntegral {A : Type u} [CommRing A] [IsDomain A]
    (O : Subalgebra A (FractionRing A)) (hO : ∀ x : FractionRing A, IsIntegral O x → x ∈ O) :
    IsIntegrallyClosed O := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.isFractionRing_subalgebra A O
  exact (isIntegrallyClosed_iff (FractionRing A)).2 fun {x} hx => ⟨⟨x, hO x hx⟩, rfl⟩

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.PushedIdealDivisibility.mul_inv_pow_mem_of_pushed {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hX : IsAffine W.variety.X)
    [IsDomain Γ(W.variety.X, ⊤)] (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ)
    (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)) (hP : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡)
    (C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (hic : ∀ x : FractionRing Γ(W.variety.X, ⊤), IsIntegral C x → x ∈ C) (t : FractionRing Γ(W.variety.X, ⊤)) (ht : t ∈ C)
    (ht0 : t ≠ 0)
    (hspan : Submodule.span C (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) '' (𝔞 : Set Γ(W.variety.X, ⊤))) =
      Submodule.span C {t}) (D : Fin r) :
    ∀ δ ∈ 𝔡 D, algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) δ * (t ^ d)⁻¹ ∈ C :=
  mul_inv_pow_mem_of_pushed_of_isIntegrallyClosed R W hX 𝔞 cidx d 𝔡 hP C (isIntegrallyClosed_of_forall_isIntegral C hic) t ht ht0 hspan D

end

end Desingularization.FunctorialResolution.LaurentCharts.PushedIdealDivisibility.Normality.PushedIdealDivisibility
