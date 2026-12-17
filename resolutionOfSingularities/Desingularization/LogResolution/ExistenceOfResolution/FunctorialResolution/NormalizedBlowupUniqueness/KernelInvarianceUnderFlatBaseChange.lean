import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.LocalizationFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.KernelInvarianceUnderFlatBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.ker_comp_restrict_eq {P S : Scheme.{u}} (s : P ⟶ S) [QuasiCompact s] (U : S.Opens) (A : P.IdealSheafData) :
    (Scheme.Hom.ker (A.subschemeι ≫ s)).comap U.ι =
      Scheme.Hom.ker ((A.comap (s ⁻¹ᵁ U).ι).subschemeι ≫ (s ∣_ U)) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback (isPullback_morphismRestrict s U).flip A).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.comap_eq_of_eq_near {X : Scheme.{u}} (I J : X.IdealSheafData) (O : X.Opens) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IdealEqOn I J O) :
    I.comap O.ι = J.comap O.ι := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    h ⟨_, U.2.image_of_isOpenImmersion O.ι⟩ (Scheme.Opens.ι_image_le _ _)]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_kernel_invariant_of_flat_base_change (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.PushforwardIdealEtaleInvariant.{u} p := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.PushforwardIdealEtaleInvariant
  intro hI0 j R W w hsh XX q hcan Jx hJx hinv d
  have : IsProper q := hcan.2.1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isLocallyNoetherian_tower_stage R W
  set A := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q with hA
  set J := A ^ d * Jx with hJ
  refine ⟨?_, ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleInvariantAtStage _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.IsLocalEtaleInvariant
    intro Y y hy a b hea heb hay hby
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isLocallyNoetherian_tower_stage R Y
    have : Etale (R.map a j) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.etale_tower_map_of_etale R a hea
    have : Etale (R.map b j) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.etale_tower_map_of_etale R b heb
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (pullback.snd q (R.map a j)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R Y) := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normalized_blowup_smooth_base_change hBF _ _ _ q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) (R.map a j) hcan.1
      rwa [hI0 j R W Y a] at this
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (pullback.snd q (R.map b j)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R Y) := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normalized_blowup_smooth_base_change hBF _ _ _ q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) (R.map b j) hcan.1
      rwa [hI0 j R W Y b] at this
    have : IsLocallyNoetherian (pullback q (R.map a j)) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd q (R.map a j))
    have : IsLocallyNoetherian (pullback q (R.map b j)) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd q (R.map b j))
    obtain ⟨θ, hθ, hθi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.exists_iso_of_isNormalizedBlowup h1 h2
    obtain ⟨O, hyO, hEq⟩ := hinv Y y hy a b hea heb hay hby θ hθ hθi
    set U := (R.T Y).p j ⁻¹ᵁ O with hU
    obtain ⟨g, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.localization_projection_factors_through_preimage R Y y O hyO
    set fa := pullback.fst q (R.map a j)
    set sa := pullback.snd q (R.map a j)
    set fb := pullback.fst q (R.map b j)
    set sb := pullback.snd q (R.map b j)
    have hAa : A.comap fa = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R Y).comap sa := by
      rw [hA, ← Scheme.IdealSheafData.comap_comp, pullback.condition,
        Scheme.IdealSheafData.comap_comp, hI0 j R W Y a]
    have hAb : (A.comap fb).comap θ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R Y).comap sa := by
      rw [hA, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        pullback.condition, ← Category.assoc, hθ, Scheme.IdealSheafData.comap_comp, hI0 j R W Y b]
    have eA : J.comap fa = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R Y).comap sa) ^ d * Jx.comap fa := by
      rw [hJ, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, hAa]
    have eB : (J.comap fb).comap θ = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R Y).comap sa) ^ d * (Jx.comap fb).comap θ := by
      rw [hJ, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
        _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, hAb]
    have hsq : IsPullback θ sa sb (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [hθ, Category.comp_id]⟩
    have kt := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback hsq (J.comap fb)
    rw [Scheme.IdealSheafData.comap_id] at kt
    have hKa : (Scheme.Hom.ker (J.subschemeι ≫ q)).comap (U.ι ≫ R.map a j) =
        Scheme.Hom.ker (((J.comap fa).comap (sa ⁻¹ᵁ U).ι).subschemeι ≫ (sa ∣_ U)) := by
      rw [Scheme.IdealSheafData.comap_comp,
        ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback (IsPullback.of_hasPullback q (R.map a j)) J, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.ker_comp_restrict_eq]
    have hKb : (Scheme.Hom.ker (J.subschemeι ≫ q)).comap (U.ι ≫ R.map b j) =
        Scheme.Hom.ker ((((J.comap fb).comap θ).comap (sa ⁻¹ᵁ U).ι).subschemeι ≫ (sa ∣_ U)) := by
      rw [Scheme.IdealSheafData.comap_comp,
        ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback (IsPullback.of_hasPullback q (R.map b j)) J, ← kt, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.ker_comp_restrict_eq]
    have hE : (J.comap fa).comap (sa ⁻¹ᵁ U).ι = ((J.comap fb).comap θ).comap (sa ⁻¹ᵁ U).ι := by
      have h' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.comap_eq_of_eq_near _ _ (sa ⁻¹ᵁ U) hEq
      rw [eA, eB, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, h']
    have main : (Scheme.Hom.ker (J.subschemeι ≫ q)).comap (U.ι ≫ R.map a j) =
        (Scheme.Hom.ker (J.subschemeι ≫ q)).comap (U.ι ≫ R.map b j) := by
      rw [hKa, hKb, hE]
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.localization_map_comp_projection, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.localization_map_comp_projection,
      ← hg, Category.assoc, Category.assoc, Scheme.IdealSheafData.comap_comp _ g,
      Scheme.IdealSheafData.comap_comp _ g, main]
  · show ((Scheme.Hom.ker (J.subschemeι ≫ q)).support : Set ((R.T W).Y j)) ⊆ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support
    rw [Scheme.Hom.support_ker]
    have hJs : (J.support : Set XX) ⊆ A.support := by
      rw [hJ, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
      rintro x (hx | hx)
      · cases d with
        | zero => simp at hx
        | succ n => rwa [Scheme.IdealSheafData.support_pow_succ] at hx
      · exact hJx hx
    refine closure_minimal ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support.isClosed
    rintro _ ⟨z, rfl⟩
    have hz : J.subschemeι z ∈ (J.support : Set XX) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨z, rfl⟩
    have h3 := hJs hz
    rw [hA, Scheme.IdealSheafData.support_comap] at h3
    rw [Scheme.Hom.comp_apply]
    exact h3

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.KernelInvarianceUnderFlatBaseChange
