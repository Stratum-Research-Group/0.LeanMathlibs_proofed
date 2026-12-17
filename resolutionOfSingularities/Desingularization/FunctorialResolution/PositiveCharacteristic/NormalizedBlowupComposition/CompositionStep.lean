import Desingularization.FunctorialResolution.CartierPullback.PullbackIdeal
import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.Composition.DensityUnderComposition
import Desingularization.FunctorialResolution.Composition.EffectiveCartierUnderComposition
import Desingularization.FunctorialResolution.CompositionOfNormalizedBlowups
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.FunctorialResolution.NormalizedBlowupCompositionClosed
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.CompositionAndGluingConditions
import Desingularization.FunctorialResolution.ProjectivityOfNormalizedBlowups
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupComposition.CompositionStep
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupComposition.isNowhereDense_of_subset_support {S W : Scheme.{u}} {π : W ⟶ S} {K : S.IdealSheafData} (h : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π K)
    {J : W.IdealSheafData} (hJ : (J.support : Set W) ⊆ (K.comap π).support) :
    IsNowhereDense (J.support : Set W) := by
  have hdense := _root_.Desingularization.FunctorialResolution.Composition.dense_compl_support_of_isEffectiveCartier (_root_.Desingularization.FunctorialResolution.Composition.isEffectiveCartier_comap_of_isNormalizedBlowup h)
  have hnd : IsNowhereDense (((K.comap π).support : Set W)) := by
    rw [IsNowhereDense, (K.comap π).support.isClosed.closure_eq, interior_eq_empty_iff_dense_compl]
    exact hdense
  exact hnd.mono hJ

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupComposition.composition_step {N Y Z : Scheme.{u}} [IsNoetherian N] (L IS K K0 : N.IdealSheafData) (ρ : Y ⟶ N) (π : Z ⟶ Y)
    (J : Y.IdealSheafData) (a eS : ℕ) (hnor : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalScheme N) (hL : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L)
    (hρ : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup ρ K) (hKnd : IsNowhereDense (K.support : Set N)) (hK : K = L ^ a * K0)
    (hK0 : (K0.support : Set N) ⊆ IS.support)
    (hIK : ∀ y : Y, ρ y ∈ (IS.support : Set N) → ρ y ∈ (K.support : Set N))
    (hπ : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π J) (hJ : (IS.comap ρ) ^ eS ≤ J) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (π ≫ ρ) (_root_.Desingularization.FunctorialResolution.Composition.composedIdeal ρ K J D) ∧
      IsNowhereDense ((_root_.Desingularization.FunctorialResolution.Composition.composedIdeal ρ K J D).support : Set N) ∧
      (∃ K0' : N.IdealSheafData, _root_.Desingularization.FunctorialResolution.Composition.composedIdeal ρ K J D = L ^ (a * D) * K0' ∧
        (K0'.support : Set N) ⊆ IS.support) ∧
      ∀ z : Z, ρ (π z) ∈ (IS.support : Set N) → ρ (π z) ∈ ((_root_.Desingularization.FunctorialResolution.Composition.composedIdeal ρ K J D).support : Set N) := by
  have : IsReduced N := _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.isReduced_of_isNormalScheme hnor
  have : IsProper ρ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.isProper_of_isNormalizedBlowup hρ
  have hnorm : ∀ x : N, x ∉ K.support →
      IsDomain (N.presheaf.stalk x) ∧ IsIntegrallyClosed (N.presheaf.stalk x) := fun x _ => hnor x
  have hIS : ∀ y : Y, y ∈ (J.support : Set Y) → ρ y ∈ (IS.support : Set N) := fun y hy =>
    _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_of_pow_le hJ hy)
  have hsupp : (J.support : Set Y) ⊆ (K.comap ρ).support := fun y hy =>
    _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.2 (hIK y (hIS y hy))
  have hJnd : IsNowhereDense (J.support : Set Y) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupComposition.isNowhereDense_of_subset_support hρ hsupp
  obtain ⟨d₀, hd₀⟩ := _root_.Desingularization.FunctorialResolution.normalizedBlowup_comp N Y Z ρ π K J hKnd hJnd hnorm hsupp hρ hπ
  obtain ⟨d₀', hd₀'⟩ := _root_.Desingularization.FunctorialResolution.CartierPullback.pullback_ideal_le N Y ρ K J hKnd hnorm hsupp hρ
  refine ⟨max d₀ d₀' + 1, fun D hD => ?_⟩
  have hD0 : D ≠ 0 := by omega
  refine ⟨hD0, hd₀ D (by omega), hKnd.mono (_root_.Desingularization.FunctorialResolution.Composition.support_composedIdeal_subset ρ K J hsupp D), ?_, ?_⟩
  · refine ⟨((K0.comap ρ) ^ D * J).map ρ, ?_, ?_⟩
    · have hM : (K.comap ρ) ^ D * J = (L ^ (a * D)).comap ρ * ((K0.comap ρ) ^ D * J) := by
        rw [hK]
        simp only [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
        ring
      show ((K.comap ρ) ^ D * J).map ρ = _
      rw [hM]
      exact _root_.Desingularization.FunctorialResolution.projective_normalized_blowup N Y ρ K _ _ hnor hKnd hρ (_root_.Desingularization.FunctorialResolution.Composition.isEffectiveCartier_pow hL _)
    · intro x hx
      rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure] at hx
      refine closure_minimal ?_ IS.support.isClosed hx
      rintro _ ⟨y, hy, rfl⟩
      rcases _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_mul hy with hy | hy
      · exact hK0 (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.1 (_root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_of_mem_support_pow hy))
      · exact hIS y hy
  · intro z hz
    have hy : π z ∈ ((K.comap ρ).support : Set Y) := _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.mem_support_comap_iff.2 (hIK _ hz)
    show ρ (π z) ∈ ((((K.comap ρ) ^ D * J).map ρ).support : Set N)
    rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
    refine subset_closure ⟨π z, ?_, rfl⟩
    rw [Scheme.IdealSheafData.support_mul, Scheme.IdealSheafData.support_pow _ _ hD0,
      TopologicalSpace.Closeds.coe_sup]
    exact Or.inl hy

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupComposition.CompositionStep
