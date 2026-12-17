import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.CanonicalSpans
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.GeneratorListsOfIdeals
universe u

section

open AlgebraicGeometry

variable {k : Type u} [Field k]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.IsFirstTwoLevelsSetup {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (_hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X)
    (𝔞 : Ideal Γ(W.variety.X, ⊤)) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ) (mc : ℕ → ℕ)
    (e : ℕ) : Prop :=
  let A := Γ(W.variety.X, ⊤)
  let K := FractionRing A
  let ι : A →ₐ[A] K := Algebra.ofId _ _
  let C := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par
  let Sj : Ideal A := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W
  let 𝔟 : Ideal A := Ideal.span {a | ι a ∈ gens 0 0}
  R.IsGenericUnresolvedPoint W w ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 ∧ mc 0 = 1 ∧
  (∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine Y.variety.X → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W,
    𝔞.map b₁.morphism.appTop.hom = 𝔞.map b₂.morphism.appTop.hom ∧ 𝔟.map b₁.morphism.appTop.hom = 𝔟.map b₂.morphism.appTop.hom) ∧
  (∀ t < 2, ∀ i < mc t, gens t i ≠ [] ∧ ∀ g ∈ gens t i, g ∈ C t i ∧ g ∈ nonZeroDivisors K) ∧
  (∀ g ∈ gens 0 0, ∃ a : A, ι a = g) ∧
  𝔟 ≤ Sj ∧
  (∃ N : ℕ, 𝔟 ≤ 𝔞 ^ N ∧ ∀ (P : Ideal A) [P.IsPrime], ¬ Sj ≤ P →
    _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔟.map (algebraMap _ (Localization.AtPrime P))) =
      _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet ((𝔞 ^ N).map (algebraMap _ (Localization.AtPrime P)))) ∧
  (∀ i < mc 1, ∃ t ∈ C 1 i, t ∈ nonZeroDivisors K ∧
    Submodule.span (C 1 i) (ι '' (𝔞 : Set A)) = Submodule.span (C 1 i) {t}) ∧
  (∀ i < mc 1, ∀ a ∈ Sj ^ e, ι a ∈ Submodule.span (C 1 i) {g | g ∈ gens 1 i}) ∧
  (∀ t < 2, ∀ i < mc t, ∀ i' < mc t,
    Submodule.span (Algebra.adjoin A ((C t i : Set K) ∪ C t i')) {g | g ∈ gens t i} =
      Submodule.span (Algebra.adjoin A ((C t i : Set K) ∪ C t i')) {g | g ∈ gens t i'}) ∧
  (∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w →
    b₂.morphism y = w → ∀ (φ₁ φ₂ : K →+* FractionRing Γ(Y.variety.X, ⊤)),
      (∀ x, φ₁ (ι x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
      (∀ x, φ₂ (ι x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
      ∀ t < 2, ∀ i < mc t, ∀ i' < mc t, _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
        ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C t i : Set K)) ∪ φ₂ '' (C t i' : Set K)))
          (φ₁ '' {g | g ∈ gens t i})).restrictScalars Γ(Y.variety.X, ⊤))
        ((Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C t i : Set K)) ∪ φ₂ '' (C t i' : Set K)))
          (φ₂ '' {g | g ∈ gens t i'})).restrictScalars Γ(Y.variety.X, ⊤)))

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.exists_list_span_eq [IsNoetherianRing A] (J : Ideal A) (hJ : J ≠ ⊥) :
    ∃ L : List A, L ≠ [] ∧ (∀ x ∈ L, x ≠ 0) ∧ Ideal.span {x | x ∈ L} = J := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  refine ⟨(S.filter (· ≠ 0)).toList, ?_, fun x hx => ?_, ?_⟩
  · intro hnil
    apply hJ
    rw [← hS]
    show Ideal.span (S : Set A) = ⊥
    rw [← Ideal.span_sdiff_singleton_zero]
    have : (S : Set A) \ {0} = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and,
        not_not]
      intro hx
      by_contra h0
      have : x ∈ (S.filter (· ≠ 0)).toList := Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hx, h0⟩)
      rw [hnil] at this
      exact List.not_mem_nil this
    rw [this, Ideal.span_empty]
  · exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
  · rw [← hS]
    show Ideal.span _ = Ideal.span (S : Set A)
    conv_rhs => rw [← Ideal.span_sdiff_singleton_zero]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_toList, Finset.mem_filter, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ne_bot_of_exists_nonZeroDivisor {J : Ideal A} (h : ∃ x ∈ J, x ∈ nonZeroDivisors A) : J ≠ ⊥ := by
  obtain ⟨x, hx, hnz⟩ := h
  intro hb
  rw [hb, Ideal.mem_bot] at hx
  exact nonZeroDivisors.ne_zero (hx ▸ hnz) rfl

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.isNormOfTower_of_pushed {s j : ℕ} {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j} {W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {𝔞 : Ideal Γ(W.variety.X, ⊤)} {r : ℕ}
    {cidx : Fin r ↪ ℕ} {d : ℕ} {𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)} (h : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 :=
  h.elim fun N hN => hN.elim fun ν hν => ⟨N, ν, hν.1, hν.2.1, hν.2.2.1, hν.2.2.2.1⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.GeneratorListsOfIdeals
