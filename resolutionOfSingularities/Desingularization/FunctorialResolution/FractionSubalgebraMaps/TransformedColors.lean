import Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartColorIdeals
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartPullbacks
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.FractionSubalgebraMaps.TransformedColors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}}
  (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) [IsAffine W.variety.X] {m : ℕ}
  {Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))} (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z))
  (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ))

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_transformed_color_iff (hoi : ∀ i (hi : i < m), IsOpenImmersion (e i hi))
    (hov : ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (hcov : ∀ z : Z, ∃ i, ∃ hi : i < m, z ∈ Set.range (e i hi).base)
    (hcl : IsClosed (R.unresolvedLocus W)) (hw : R.IsGenericUnresolvedPoint W w) (J : (R.localStage W w).IdealSheafData)
    (hJs : (J.support : Set (R.localStage W w)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber R W w)
    (hold : ∀ i < m, ∀ m' : ℕ, Sum.inl m' ∈ NC →
      (∀ (Q : Ideal (Cn i)) [Q.IsPrime], ¬ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ Q →
        (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inl m') ≤ Q ↔ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W (Cn i) m' ≤ Q)) ∧
      ∀ Q ∈ (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inl m')).minimalPrimes, ¬ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ Q)
    (hnot : ∀ i < m, ∀ m' : ℕ, Sum.inl m' ∉ NC → ∀ (Q : Ideal (Cn i)) [Q.IsPrime],
      Q.comap (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W inferInstance w).asIdeal →
        ¬ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W (Cn i) m' ≤ Q)
    (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (m' : ℕ) (i : ℕ) (hi : i < m) (Q : Spec (CommRingCat.of (Cn i)))
    (hQ : (e i hi) Q = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x) :
    x ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ) (J.support : Set (R.localStage W w)) (R.localStageToStage W w ⁻¹' (R.tower W).B j m') ↔
      Sum.inl m' ∈ NC ∧ _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inl m') ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal := by
  have key : ∀ (y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (i'' : ℕ) (hi'' : i'' < m) (Q'' : Spec (CommRingCat.of (Cn i'')))
      (hQ'' : (e i'' hi'') Q'' = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ y),
      y ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ⁻¹' (R.localStageToStage W w ⁻¹' (R.tower W).B j m') \ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ⁻¹' (J.support : Set (R.localStage W w)) ↔
        _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W (Cn i'') m' ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q'').asIdeal ∧
          ¬ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (Cn i'')) ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q'').asIdeal := by
    intro y i'' hi'' Q'' hQ''
    rw [Set.mem_sdiff, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage,
      _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_color_iff R W w ν σ e i'' hi'' (hov i'' hi'') y Q'' hQ'' m',
      SetLike.mem_coe, _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_center_support_iff R W w ν σ e hcl hw J hJs i'' hi'' (hov i'' hi'') y Q'' hQ'']
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet
  by_cases hNC : Sum.inl m' ∈ NC
  · constructor
    · intro hb
      refine ⟨hNC, ?_⟩
      by_contra hn
      let N' : Set Z := (e i hi).base '' (PrimeSpectrum.zeroLocus (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inl m') : Set (Cn i)))ᶜ
      have hN'o : IsOpen N' :=
        (e i hi).isOpenEmbedding.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
      have hxN : x ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ⁻¹' N' :=
        ⟨Q, fun hz => hn ((PrimeSpectrum.mem_zeroLocus _ _).1 hz), hQ⟩
      obtain ⟨y, hyN, hyT⟩ := mem_closure_iff.1 hb _ (hN'o.preimage (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ).continuous) hxN
      obtain ⟨Q'', hQ''z, hQ''⟩ := hyN
      have h2 := (key y i hi Q'' hQ'').1 hyT
      exact hQ''z ((PrimeSpectrum.mem_zeroLocus _ _).2 (((hold i hi m' hNC).1 _ h2.2).2 h2.1))
    · rintro ⟨-, hle⟩
      obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hle
      haveI := hP.1.1
      have hPS := (hold i hi m' hNC).2 P hP
      have hcolP := ((hold i hi m' hNC).1 P hPS).1 hP.1.2
      let P' : Spec (CommRingCat.of (Cn i)) := ⟨P, inferInstance⟩
      have hsp : P' ⤳ Q := (PrimeSpectrum.le_iff_specializes (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum P') (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q)).1 hPQ
      have hz : (e i hi) P' ⤳ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x := hQ ▸ hsp.map (e i hi).continuous
      haveI := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isIso_stalkMap_chartPullbackFst R W w ν σ x
      obtain ⟨y, hyx, hy⟩ := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.exists_generization_lift (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ) x _ hz
      have hyT := (key y i hi P' hy.symm).2 ⟨hcolP, hPS⟩
      exact closure_mono (Set.singleton_subset_iff.2 hyT) (specializes_iff_mem_closure.1 hyx)
  · have hT : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ⁻¹' (R.localStageToStage W w ⁻¹' (R.tower W).B j m') \
        _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ⁻¹' (J.support : Set (R.localStage W w)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨i'', hi'', Q'', hQ''⟩ := hcov (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ y)
      have h2 := (key y i'' hi'' Q'' hQ'').1 hy
      exact hnot i'' hi'' m' hNC _ (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_chart_prime_le R W w ν σ e i'' hi'' (hov i'' hi'') y Q'' hQ'') h2.1
    rw [hT, closure_empty]
    simp [hNC]

end

end Desingularization.FunctorialResolution.FractionSubalgebraMaps.TransformedColors
