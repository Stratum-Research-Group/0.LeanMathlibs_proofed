import Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartColorIdeals
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartPullbacks
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.NormalCrossingsOnCharts
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsLocusOpen
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.FractionSubalgebraMaps.ExceptionalColorsGood
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}}
  (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) [IsAffine W.variety.X] {m : ℕ}
  {Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))} (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z))
  (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ))

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isClosed_exceptionalLocal (hoi : ∀ i (hi : i < m), IsOpenImmersion (e i hi))
    (hov : ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (hcov : ∀ z : Z, ∃ i, ∃ hi : i < m, z ∈ Set.range (e i hi).base)
    (hcolC : ∀ i < m, ∀ c ∈ NC, ∀ g ∈ col i c, g ∈ Cn i)
    (hovl : ∀ i < m, ∀ i' < m, ∀ c ∈ NC,
      Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i c} =
        Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i' c})
    (c : ℕ) : IsClosed (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalLocal R W w ν σ m Cn col NC e c) := by
  by_cases hNC : Sum.inr c ∈ NC
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨i, hi, Q, hQ⟩ := hcov (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x)
    have hn : ¬ _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inr c) ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal := fun h =>
      hx ((_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_exceptional_color_iff R W w ν σ e col NC hoi hov hcolC hovl x c i hi Q hQ).2 ⟨hNC, h⟩)
    refine ⟨_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ⁻¹'
      ((e i hi).base '' (PrimeSpectrum.zeroLocus (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inr c) : Set (Cn i)))ᶜ), ?_, ?_, ?_⟩
    · rintro y ⟨Q', hQ'z, hQ'⟩ hy
      exact hQ'z ((PrimeSpectrum.mem_zeroLocus _ _).2
        ((_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_exceptional_color_iff R W w ν σ e col NC hoi hov hcolC hovl y c i hi Q' hQ').1 hy).2)
    · exact ((e i hi).isOpenEmbedding.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).preimage
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ).continuous
    · exact ⟨Q, fun hz => hn ((PrimeSpectrum.mem_zeroLocus _ _).1 hz), hQ⟩
  · convert isClosed_empty
    exact Set.eq_empty_of_forall_notMem fun x hx => hNC hx.1

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.iUnion_exceptionalLocal_eq (hoi : ∀ i (hi : i < m), IsOpenImmersion (e i hi))
    (hov : ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (hcov : ∀ z : Z, ∃ i, ∃ hi : i < m, z ∈ Set.range (e i hi).base)
    (hcl : IsClosed (R.unresolvedLocus W)) (hw : R.IsGenericUnresolvedPoint W w) (J : (R.localStage W w).IdealSheafData)
    (hJs : (J.support : Set (R.localStage W w)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber R W w)
    (hcolC : ∀ i < m, ∀ c ∈ NC, ∀ g ∈ col i c, g ∈ Cn i)
    (hovl : ∀ i < m, ∀ i' < m, ∀ c ∈ NC,
      Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i c} =
        Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i' c})
    (hnew : ∀ i < m, ∀ (Q : Ideal (Cn i)) [Q.IsPrime],
      Q.comap (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W inferInstance w).asIdeal →
        ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ Q ↔
          ∃ c, Sum.inr c ∈ NC ∧ _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inr c) ≤ Q)) :
    (⋃ c, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalLocal R W w ν σ m Cn col NC e c) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ⁻¹' (J.support : Set (R.localStage W w)) := by
  ext x
  obtain ⟨i, hi, Q, hQ⟩ := hcov (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x)
  rw [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe,
    _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_center_support_iff R W w ν σ e hcl hw J hJs i hi (hov i hi) x Q hQ,
    hnew i hi _ (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_chart_prime_le R W w ν σ e i hi (hov i hi) x Q hQ)]
  exact exists_congr fun c => _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_exceptional_color_iff R W w ν σ e col NC hoi hov hcolC hovl x c i hi Q hQ

end

section

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.exceptional_colors_good : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExceptionalColorsGood.{u} := by
  intro k _ _ p _ _ s j R W hW _ w 𝔞 n mc gens par col NC hc Nj Z ν σ K2 KK₀ n' c0 e hA J hJ hJs
  haveI := hW
  have hcl : IsClosed (R.unresolvedLocus W) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isClosed_singularImage k p s j R W
  obtain ⟨hw, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcolC, hlast, hold, hnot, hnew, hovl, -⟩ := hc
  obtain ⟨hνN, -, hσN, -, -, -, -, -, -, -, hoi, hcov, hov⟩ := hA
  exact ⟨fun c => _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isClosed_exceptionalLocal R W w ν σ e col NC hoi hov hcov hcolC hovl c,
    _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.iUnion_exceptionalLocal_eq R W w ν σ e col NC hoi hov hcov hcl hw J hJs hcolC hovl hnew,
    fun b => _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isNormalCrossingsAt_chartPullback R W w ν σ e col NC hoi hov hcov hcl hw J hJ hJs K2 hνN hσN hcolC hovl hold hnot
      (fun i hi Q _ hQ => ⟨(hlast i hi Q hQ).1, (hlast i hi Q hQ).2.1, (hlast i hi Q hQ).2.2.1,
        (hlast i hi Q hQ).2.2.2.2⟩) b⟩

end

end Desingularization.FunctorialResolution.FractionSubalgebraMaps.ExceptionalColorsGood
