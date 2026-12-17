import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.GenericBasePoints.BaseAtGenericPoint
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsLocusOpen
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SingularLocusIdeal.Canonicity
import Desingularization.FunctorialResolution.SmoothPairIndependence.ResidueRanks
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.BaseAffinePatches
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

section

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

section

variable {k : Type u} [Field k] {s : ℕ}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.finiteType_sections (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] : Algebra.FiniteType k Γ(W.variety.X, ⊤) := by
  have h : (W.variety.s.appTop.hom).FiniteType := HasRingHomProperty.appTop @LocallyOfFiniteType W.variety.s W.variety.lft
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).FiniteType :=
    RingHom.FiniteType.of_surjective _ (fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, by simp⟩)
  exact RingHom.finiteType_algebraMap.mp (h.comp h2)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.isReduced_sections (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : IsReduced Γ(W.variety.X, ⊤) := by
  have := W.variety.reduced; infer_instance

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.sectionsAlgHom {W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) : Γ(W.variety.X, ⊤) →ₐ[k] Γ(Y.variety.X, ⊤) :=
  { b.morphism.appTop.hom with
    commutes' := fun c => by
      have h := congrArg (fun g : Y.variety.X ⟶ Spec (CommRingCat.of k) =>
        g.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) b.comp_structureMorphism
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h }

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.mem_primeAt_iff (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X) (f : Γ(W.variety.X, ⊤)) :
    f ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal ↔ w ∉ W.variety.X.basicOpen f := by
  rw [_root_.Desingularization.FunctorialResolution.GenericBasePoints.mem_basicOpen_iff_notMem_primeIdeal, not_not]; rfl

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.comap_primeAt {W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (hW : IsAffine W.variety.X) (hY : IsAffine Y.variety.X) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (y : Y.variety.X) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.comap b.morphism.appTop.hom = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW (b.morphism y)).asIdeal := by
  ext f
  rw [Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.mem_primeAt_iff, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.mem_primeAt_iff, ← Scheme.preimage_basicOpen_top]
  rfl

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.toSpecΓ_eq_primeAt (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X) : W.variety.X.toSpecΓ w = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w := by
  apply PrimeSpectrum.ext
  ext f
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.mem_primeAt_iff, ← not_iff_not, not_not, ← Scheme.toSpecΓ_preimage_basicOpen]
  exact Iff.rfl

variable [PerfectField k] {j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.zeroLocus_singularIdeal (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine Y.variety.X] :
    PrimeSpectrum.zeroLocus (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y : Set Γ(Y.variety.X, ⊤)) = Y.variety.X.toSpecΓ '' R.unresolvedLocus Y := by
  have hcl : IsClosed (Y.variety.X.toSpecΓ '' R.unresolvedLocus Y) :=
    Y.variety.X.toSpecΓ.isClosedMap _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isClosed_singularImage k p s j R Y)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal, _root_.Desingularization.FunctorialResolution.SingularLocusIdeal.span_vanishing_eq, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  exact hcl.closure_eq

omit [PerfectField k] in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.isRadical_singularIdeal (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y).IsRadical := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal, _root_.Desingularization.FunctorialResolution.SingularLocusIdeal.span_vanishing_eq]; exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.prime_mem_minimalPrimes_of_isGen (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (y : Y.variety.X)
    (hy : R.IsGenericUnresolvedPoint Y y) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y).minimalPrimes := by
  have hz := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.zeroLocus_singularIdeal p R Y
  have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal := by
    have : Y.variety.X.toSpecΓ y ∈ PrimeSpectrum.zeroLocus (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y : Set Γ(Y.variety.X, ⊤)) := hz ▸ ⟨y, hy.1, rfl⟩
    rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.toSpecΓ_eq_primeAt Y hY] at this
    exact fun z hz => this hz
  refine ⟨⟨(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).isPrime, hle⟩, fun q hq hqp => ?_⟩
  obtain ⟨hq, hIq⟩ := hq
  have hmem : (⟨q, hq⟩ : PrimeSpectrum Γ(Y.variety.X, ⊤)) ∈ PrimeSpectrum.zeroLocus (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y : Set Γ(Y.variety.X, ⊤)) :=
    fun z hz => hIq hz
  rw [hz] at hmem
  obtain ⟨x, hx, hxq⟩ := hmem
  have hsp : Y.variety.X.toSpecΓ x ⤳ Y.variety.X.toSpecΓ y := by
    rw [hxq, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.toSpecΓ_eq_primeAt Y hY]
    exact (PrimeSpectrum.le_iff_specializes (⟨q, hq⟩ : PrimeSpectrum _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y)).mp hqp
  have hsp' : x ⤳ y := Y.variety.X.toSpecΓ.isOpenEmbedding.isInducing.specializes_iff.mp hsp
  have := hy.2 x hx hsp'
  subst this
  have h2 := congrArg PrimeSpectrum.asIdeal hxq
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.toSpecΓ_eq_primeAt Y hY] at h2
  exact h2.le

end

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.exists_smooth_away_of_isGen : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothBaseNeighborhoodExists.{u} := by
  intro k _ _ p _ _ s j R W w hW hwgen hIS Y hY y hy b₁ b₂ h₁ h₂
  haveI := hW
  haveI := hY
  haveI : Algebra.FiniteType k Γ(Y.variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.finiteType_sections Y
  refine ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.finiteType_sections Y, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.isReduced_sections Y, ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.sectionsAlgHom b₁, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.sectionsAlgHom b₂, rfl, rfl⟩, ?_⟩
  have hsmooth : ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b.morphism.appTop.hom.Smooth := fun b =>
    HasRingHomProperty.appTop @Smooth b.morphism b.smooth
  have hcomap : ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b.morphism y = w →
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.comap b.morphism.appTop.hom = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal := by
    intro b hb; rw [← hb]; exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.comap_primeAt hW hY b y
  have hmapI : ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b.morphism.appTop.hom = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y := fun b =>
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W Y hW hY b
  let lOf : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W → ℕ := fun b => letI := b.morphism.appTop.hom.toAlgebra
    Module.finrank (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.ResidueField
      ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.ResidueField ⊗[Γ(Y.variety.X, ⊤)] Ω[Γ(Y.variety.X, ⊤)⁄Γ(W.variety.X, ⊤)])
  have hform : ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b.morphism y = w →
      Module.finrank (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.ResidueField
          ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.ResidueField ⊗[Γ(Y.variety.X, ⊤)] Ω[Γ(Y.variety.X, ⊤)⁄k]) =
        Module.finrank (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal.ResidueField
          ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal.ResidueField ⊗[Γ(W.variety.X, ⊤)] Ω[Γ(W.variety.X, ⊤)⁄k]) + lOf b := by
    intro b hb
    letI : Algebra Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤) := b.morphism.appTop.hom.toAlgebra
    haveI : IsScalarTower k Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤) :=
      IsScalarTower.of_algebraMap_eq (fun c => ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.sectionsAlgHom b).commutes c).symm)
    haveI : Algebra.Smooth Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤) := RingHom.smooth_algebraMap.mp (hsmooth b)
    have h := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.finrank_residue k Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
    rw [_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.finrank_congr_prime Ω[Γ(W.variety.X, ⊤)⁄k]
      ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.comap (algebraMap Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤))) _ (hcomap b hb)] at h
    exact h
  have hl : lOf b₂ = lOf b₁ := by
    have e1 := hform b₁ h₁
    have e2 := hform b₂ h₂
    omega
  have he : lOf b₁ = 0 ∨ Infinite (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.ResidueField := by
    by_cases hfin : Finite (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.ResidueField
    · left
      letI : Algebra Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤) := b₁.morphism.appTop.hom.toAlgebra
      have hP : ∀ z ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal, ∃ u ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal,
          u * z ∈ ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.comap (algebraMap Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤))).map
            (algebraMap Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤)) := by
        intro z hz
        have hJ : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.comap (algebraMap Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤))).map
            (algebraMap Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y := by
          show ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.comap b₁.morphism.appTop.hom).map b₁.morphism.appTop.hom = _
          rw [hcomap b₁ h₁, ← hIS, hmapI]
        rw [hJ]
        exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_mul_mem (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.isRadical_singularIdeal R Y) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.prime_mem_minimalPrimes_of_isGen p R Y hY y hy) hz
      haveI := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.kaehler_residue_subsingleton (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal hP
      exact Module.finrank_zero_of_subsingleton
    · right; exact not_finite_iff_infinite.mp hfin
  have hfr : ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, ∃ r ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal, (letI := b.morphism.appTop.hom.toAlgebra
      Module.Free (Localization.Away r) (LocalizedModule.Away r Ω[Γ(Y.variety.X, ⊤)⁄Γ(W.variety.X, ⊤)]) ∧
      Module.finrank (Localization.Away r) (LocalizedModule.Away r Ω[Γ(Y.variety.X, ⊤)⁄Γ(W.variety.X, ⊤)]) = lOf b) := by
    intro b
    letI : Algebra Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤) := b.morphism.appTop.hom.toAlgebra
    haveI : Algebra.Smooth Γ(W.variety.X, ⊤) Γ(Y.variety.X, ⊤) := RingHom.smooth_algebraMap.mp (hsmooth b)
    exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_free_away (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
  obtain ⟨r₁, hr₁, hf₁⟩ := hfr b₁
  obtain ⟨r₂, hr₂, hf₂⟩ := hfr b₂
  have hs : r₁ * r₂ ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal := fun h =>
    ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).isPrime.mem_or_mem h).elim hr₁ hr₂
  haveI := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.nontrivial_away_base (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal hs
  refine ⟨r₁ * r₂, lOf b₁, hs, he, ?_⟩
  intro b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
  rcases hb with hb | hb <;> rw [hb]
  · letI : Algebra (Localization.Away r₁) (Localization.Away (r₁ * r₂)) :=
      (IsLocalization.Away.awayToAwayRight (S := Localization.Away r₁) r₁ r₂).toAlgebra
    haveI : IsScalarTower Γ(Y.variety.X, ⊤) (Localization.Away r₁) (Localization.Away (r₁ * r₂)) :=
      IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.Away.awayToAwayRight_eq r₁ r₂ x).symm)
    exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_generators_per_map b₁.morphism.appTop.hom.toAlgebra
      ((algebraMap Γ(Y.variety.X, ⊤) (Localization.Away (r₁ * r₂))).comp b₁.morphism.appTop.hom).toAlgebra rfl r₁ (r₁ * r₂)
      (letI := b₁.morphism.appTop.hom.toAlgebra; RingHom.smooth_algebraMap.mp (hsmooth b₁)) _ hf₁
  · letI : Algebra (Localization.Away r₂) (Localization.Away (r₁ * r₂)) :=
      (IsLocalization.Away.awayToAwayLeft (S := Localization.Away r₂) r₂ r₁).toAlgebra
    haveI : IsScalarTower Γ(Y.variety.X, ⊤) (Localization.Away r₂) (Localization.Away (r₁ * r₂)) :=
      IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.Away.awayToAwayLeft_eq r₂ r₁ x).symm)
    exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.exists_generators_per_map b₂.morphism.appTop.hom.toAlgebra
      ((algebraMap Γ(Y.variety.X, ⊤) (Localization.Away (r₁ * r₂))).comp b₂.morphism.appTop.hom).toAlgebra rfl r₂ (r₁ * r₂)
      (letI := b₂.morphism.appTop.hom.toAlgebra; RingHom.smooth_algebraMap.mp (hsmooth b₂)) _ (hl ▸ hf₂)

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.BaseAffinePatches.BaseAffinePatches
