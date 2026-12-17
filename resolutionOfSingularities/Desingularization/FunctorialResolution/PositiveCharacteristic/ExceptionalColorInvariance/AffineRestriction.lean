import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.ExtendedIdealInvariance
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.AffineChartPoints
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.DomainNeighborhoods
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.GlobalCenterSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.AffineRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.preimage_exceptionalOnCharts_eq {A : Type u} [CommRing A] {Z Za U : Scheme.{u}} [IsAffine U] (m : ℕ)
    (Cn : ℕ → Subalgebra A (FractionRing A)) (col : ℕ → ℕ ⊕ ℕ → List (FractionRing A)) (NC : Finset (ℕ ⊕ ℕ))
    (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z)) [∀ i hi, IsOpenImmersion (e i hi)]
    (hcov : ∀ z : Z, ∃ i, ∃ hi : i < m, z ∈ Set.range (e i hi).base)
    (πZ : Z ⟶ Spec (CommRingCat.of A))
    (he : ∀ i (hi : i < m), e i hi ≫ πZ = Spec.map (CommRingCat.ofHom (algebraMap A (Cn i))))
    (hcol : ∀ i < m, ∀ c ∈ NC, ∀ g ∈ col i c, g ∈ Cn i)
    (βa βb : U ⟶ Spec (CommRingCat.of A)) (fa fb : Za ⟶ Z) (u : Za ⟶ U)
    (ha : fa ≫ πZ = u ≫ βa) (hb : fb ≫ πZ = u ≫ βb)
    (hnzd : ∀ z : Za, ∀ t ∈ nonZeroDivisors Γ(U, ⊤),
      (u.appTop ≫ Za.presheaf.germ ⊤ z trivial).hom t ∈ nonZeroDivisors (Za.presheaf.stalk z))
    (hβa : ∀ a ∈ nonZeroDivisors A,
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop).hom a ∈ nonZeroDivisors Γ(U, ⊤))
    (hβb : ∀ a ∈ nonZeroDivisors A,
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop).hom a ∈ nonZeroDivisors Γ(U, ⊤))
    (φ₁ φ₂ : FractionRing A →+* FractionRing Γ(U, ⊤))
    (hφ₁ : ∀ a, φ₁ (algebraMap A _ a) =
      algebraMap Γ(U, ⊤) _ (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βa.appTop).hom a))
    (hφ₂ : ∀ a, φ₂ (algebraMap A _ a) =
      algebraMap Γ(U, ⊤) _ (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ βb.appTop).hom a))
    (P : Ideal Γ(U, ⊤)) (hunit : ∀ s ∉ P, ∀ z : Za, IsUnit ((u.appTop ≫ Za.presheaf.germ ⊤ z trivial).hom s))
    (hagree : ∀ i < m, ∀ i' < m, ∀ c ∈ NC, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P
      ((Submodule.span (Algebra.adjoin Γ(U, ⊤) ((φ₁ '' (Cn i : Set (FractionRing A))) ∪
        φ₂ '' (Cn i' : Set (FractionRing A)))) (φ₁ '' {g | g ∈ col i c})).restrictScalars Γ(U, ⊤))
      ((Submodule.span (Algebra.adjoin Γ(U, ⊤) ((φ₁ '' (Cn i : Set (FractionRing A))) ∪
        φ₂ '' (Cn i' : Set (FractionRing A)))) (φ₂ '' {g | g ∈ col i' c})).restrictScalars Γ(U, ⊤)))
    (c : ℕ) : fa ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalOnCharts m Cn col NC e c = fb ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalOnCharts m Cn col NC e c := by
  ext z
  constructor
  · rintro ⟨hNC, i, hi, Q, hQ, hle⟩
    obtain ⟨i', hi', q', hq'⟩ := hcov (fb z)
    refine ⟨hNC, i', hi', q', hq', ?_⟩
    exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.mem_chart_iff πZ (e i hi) (e i' hi') (he i hi) (he i' hi') {g | g ∈ col i (Sum.inr c)}
      {g | g ∈ col i' (Sum.inr c)} (hcol i hi _ hNC) (hcol i' hi' _ hNC) βa βb fa fb u ha hb hnzd hβa hβb
      φ₁ φ₂ hφ₁ hφ₂ P hunit (hagree i hi i' hi' _ hNC) z Q q' hQ hq').mp hle
  · rintro ⟨hNC, i', hi', Q', hQ', hle⟩
    obtain ⟨i, hi, q, hq⟩ := hcov (fa z)
    refine ⟨hNC, i, hi, q, hq, ?_⟩
    exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.mem_chart_iff πZ (e i hi) (e i' hi') (he i hi) (he i' hi') {g | g ∈ col i (Sum.inr c)}
      {g | g ∈ col i' (Sum.inr c)} (hcol i hi _ hNC) (hcol i' hi' _ hNC) βa βb fa fb u ha hb hnzd hβa hβb
      φ₁ φ₂ hφ₁ hφ₂ P hunit (hagree i hi i' hi' _ hNC) z q Q' hq hQ').mpr hle

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.isGenericUnresolvedPoint_restrict (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (U : Y.variety.X.Opens) [IsAffine U] (y : Y.variety.X) (hyU : y ∈ U)
    (hy : R.IsGenericUnresolvedPoint Y y) : R.IsGenericUnresolvedPoint (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U) ⟨y, hyU⟩ := by
  have hS : R.unresolvedLocus (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U) = U.ι ⁻¹' R.unresolvedLocus Y := by
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.singularImage_eq_preimage R _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrictHom U (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id Y))]
    rfl
  refine ⟨?_, fun x hx hxy => ?_⟩
  · rw [hS]; exact hy.1
  · rw [hS] at hx
    have h1 : U.ι x ⤳ U.ι ⟨y, hyU⟩ := hxy.map U.ι.continuous
    have h2 := hy.2 _ hx h1
    exact U.ι.isOpenEmbedding.injective h2

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.isDomain_restrict (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (U : Y.variety.X.Opens) [IsAffine U] [IsDomain Γ(Y.variety.X, U)] :
    IsDomain Γ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.AffineOpenRestriction.restrict Y U).variety.X, ⊤) :=
  Function.Injective.isDomain (U.topIso.hom.hom : Γ(U, ⊤) →+* Γ(Y.variety.X, U))
    (U.topIso.commRingCatIsoToRingEquiv.injective)

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.AffineRestriction
