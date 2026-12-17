import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.FunctorialResolution.SingularLocusIdeal.Canonicity
import Desingularization.FunctorialResolution.NormalizedTower.StageNormalization
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.Composition.DensityUnderComposition
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.LocalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

variable {k : Type u} [Field k] {j : ℕ}

theorem mem_support_singularIdeal_iff [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (y : W.scheme) :
    y ∈ (Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).support ↔ y ∈ R.singularImage W := by
  have hS := SmoothBaseChangeOfTower.singularLocus_closed R W
  change y ∈ W.scheme.zeroLocus (singularLocusIdeal R W : Set Γ(W.scheme, ⊤)) ↔ _
  unfold singularLocusIdeal
  have key := W.scheme.toSpecΓ.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image
    (R.singularImage W)
  rw [hS.closure_eq] at key
  rw [SingularLocusIdeal.span_vanishing_eq, ← Scheme.toSpecΓ_preimage_zeroLocus,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  exact (Set.ext_iff.1 key y).symm

theorem eq_closedPoint_of_mem_support [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (w : W.scheme)
    (hw : R.IsGenericSingularPoint W w) (x : R.localScheme W w)
    (hx : locToVariety R W w x ∈ (Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).support) :
    R.localSchemeToSpecStalk W w x = IsLocalRing.closedPoint (W.scheme.presheaf.stalk w) := by
  have h := (mem_support_singularIdeal_iff R W _).1 hx
  have hp : W.scheme.fromSpecStalk w (R.localSchemeToSpecStalk W w x) ⤳ w := by
    have hr : W.scheme.fromSpecStalk w (R.localSchemeToSpecStalk W w x) ∈
        Set.range (W.scheme.fromSpecStalk w) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    exact hr
  have heq : W.scheme.fromSpecStalk w (R.localSchemeToSpecStalk W w x) = w :=
    hw.2 _ (by simpa [locToVariety] using h) hp
  apply (W.scheme.fromSpecStalk w).isEmbedding.injective
  rw [heq, Scheme.fromSpecStalk_closedPoint]

theorem support_extended_singularIdeal_subset_closedPoint [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (w : W.scheme)
    (hw : R.IsGenericSingularPoint W w) :
    ((extendToLocalization R W w (singularLocusIdeal R W)).support : Set (R.localScheme W w)) ⊆
      R.localSchemeToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.scheme.presheaf.stalk w)} := by
  intro x hx
  rw [Scheme.IdealSheafData.support_comap] at hx
  exact eq_closedPoint_of_mem_support R W w hw x hx

theorem mem_support_of_not_normal [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (w : W.scheme)
    (x : R.localScheme W w)
    (hx : ¬ (IsDomain ((R.localScheme W w).presheaf.stalk x) ∧
      IsIntegrallyClosed ((R.localScheme W w).presheaf.stalk x))) :
    x ∈ (extendToLocalization R W w (singularLocusIdeal R W)).support := by
  rw [Scheme.IdealSheafData.support_comap]
  show locToVariety R W w x ∈ (Scheme.IdealSheafData.ofIdealTop (singularLocusIdeal R W)).support
  rw [mem_support_singularIdeal_iff]
  refine ⟨Limits.pullback.fst ((R.T W).toBase j) (W.scheme.fromSpecStalk w) x, ?_, ?_⟩
  · intro hreg
    have := hreg
    have := RegularityAlongSmooth.localization_stalk_iso W.scheme ((R.T W).stage j)
      ((R.T W).toBase j) w x
    have : IsRegularLocalRing ((R.localScheme W w).presheaf.stalk x) :=
      IsRegularLocalRing.of_ringEquiv
        (asIso (Scheme.Hom.stalkMap (Limits.pullback.fst ((R.T W).toBase j)
          (W.scheme.fromSpecStalk w)) x)).commRingCatIsoToRingEquiv
    exact hx ⟨inferInstance,
      Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩
  · have h := congrArg (fun g => g.base x)
      (Limits.pullback.condition (f := (R.T W).toBase j) (g := W.scheme.fromSpecStalk w))
    exact h

theorem isEffectiveCartier_span_nonZeroDivisor (X : Scheme.{u}) [IsAffine X] (c : Γ(X, ⊤))
    (hc : c ∈ nonZeroDivisors Γ(X, ⊤)) :
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {c})) := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top X⟩, c, trivial, hc, ?_⟩
  show Ideal.map _ _ = _
  rw [Ideal.map_span, Set.image_singleton]
  congr 2
  simp

theorem isNowhereDense_support_of_isEffectiveCartier {X : Scheme.{u}} {E : X.IdealSheafData} (hE : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor E) :
    IsNowhereDense (E.support : Set X) := by
  rw [IsNowhereDense, E.support.isClosed.closure_eq, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨U, f, hxU, hf, hI⟩ := hE x
  obtain ⟨g, hgV, hxg⟩ := U.2.exists_basicOpen_le
    (V := ⟨interior (E.support : Set X), isOpen_interior⟩) ⟨x, hx⟩ hxU
  have hbot : X.basicOpen (g * f) = ⊥ := by
    rw [Scheme.basicOpen_mul, eq_bot_iff]
    rintro y ⟨hyg, hyf⟩
    have hyS : y ∈ E.support := interior_subset (hgV hyg)
    have hz := (E.mem_support_iff_of_mem (X.basicOpen_le g hyg)).1 hyS
    rw [hI, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton] at hz
    exact absurd hyf hz
  have hnil : IsNilpotent (g * f) := by
    rw [← PrimeSpectrum.basicOpen_eq_bot_iff, ← U.2.fromSpec_preimage_basicOpen, hbot]
    rfl
  obtain ⟨n, hn⟩ := hnil
  have hn' : g ^ (n + 1) * f ^ (n + 1) = 0 := by
    rw [← mul_pow, pow_succ, hn, zero_mul]
  have hg : g ^ (n + 1) = 0 :=
    (mem_nonZeroDivisors_iff.1 (pow_mem hf (n + 1))).2 _ hn'
  have : X.basicOpen g = ⊥ := by
    rw [← Scheme.basicOpen_pow X g n.succ_pos, hg, Scheme.basicOpen_zero]
  rw [this] at hxg
  exact hxg

end Desingularization.FunctorialResolution.LocalBlowupTower
