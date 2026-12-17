import Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartPullbacks
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.NonZeroDivisors
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartColorIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

abbrev _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal {A : Type u} [CommRing A] (Cn : ℕ → Subalgebra A (FractionRing A))
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing A)) (i : ℕ) (c : ℕ ⊕ ℕ) : Ideal (Cn i) :=
  Ideal.span {x : Cn i | (x : FractionRing A) ∈ col i c}

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}}
  (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) [IsAffine W.variety.X] {m : ℕ}
  {Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))} (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z))
  (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ))

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chart_independent (hoi : ∀ i (hi : i < m), IsOpenImmersion (e i hi))
    (hov : ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (hcolC : ∀ i < m, ∀ c ∈ NC, ∀ g ∈ col i c, g ∈ Cn i)
    (hovl : ∀ i < m, ∀ i' < m, ∀ c ∈ NC,
      Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i c} =
        Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i' c})
    (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (c : ℕ ⊕ ℕ) (hc : c ∈ NC)
    (i : ℕ) (hi : i < m) (Q : Spec (CommRingCat.of (Cn i))) (hQ : (e i hi) Q = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x)
    (i' : ℕ) (hi' : i' < m) (Q' : Spec (CommRingCat.of (Cn i'))) (hQ' : (e i' hi') Q' = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x)
    (h' : _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i' c ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal) : _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i c ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal := by
  haveI := hoi i hi
  haveI := hoi i' hi'
  refine (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.exists_stalkEquiv_localization R W w ν σ e i hi (hov i hi) x Q hQ).elim fun ψ hψ => ?_
  refine (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.exists_stalkEquiv_localization R W w ν σ e i' hi' (hov i' hi') x Q' hQ').elim fun ψ' hψ' => ?_
  have hmax := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_maximalIdeal_comp_localization (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal ψ
  have hmax' := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_maximalIdeal_comp_localization (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal ψ'
  let f : Cn i →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x :=
    (ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x).comp
      (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal))
  let f' : Cn i' →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x :=
    (ψ' : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x).comp
      (algebraMap (CommRingCat.of (Cn i')) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal))
  have hff : ∀ a : Γ(W.variety.X, ⊤), f (algebraMap Γ(W.variety.X, ⊤) (Cn i) a) = f' (algebraMap Γ(W.variety.X, ⊤) (Cn i') a) :=
    fun a => (hψ a).trans (hψ' a).symm
  have hn : ∀ a ∈ nonZeroDivisors Γ(W.variety.X, ⊤), f (algebraMap Γ(W.variety.X, ⊤) (Cn i) a) ∈ nonZeroDivisors _ :=
    fun a ha => _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.stalkEquiv_mem_nonZeroDivisors W i Q ψ a ha
  have key := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.span_image_le_of_eq_on_base (Cn i) (Cn i') f f' hff hn {g | g ∈ col i c} {g | g ∈ col i' c}
    (hcolC i hi c hc) (hcolC i' hi' c hc) (hovl i hi i' hi' c hc)
  simp only [Set.mem_ofPred_eq] at key
  have h1 : (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i' c).map f' ≤ IsLocalRing.maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.2 (h'.trans_eq hmax'.symm)
  have h2 : (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i c).map f ≤ (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i' c).map f' := by
    rw [Ideal.map_span, Ideal.map_span]; exact key
  exact (Ideal.map_le_iff_le_comap.1 (h2.trans h1)).trans_eq hmax

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_exceptional_color_iff (hoi : ∀ i (hi : i < m), IsOpenImmersion (e i hi))
    (hov : ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (hcolC : ∀ i < m, ∀ c ∈ NC, ∀ g ∈ col i c, g ∈ Cn i)
    (hovl : ∀ i < m, ∀ i' < m, ∀ c ∈ NC,
      Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i c} =
        Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i' c})
    (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (c : ℕ) (i : ℕ) (hi : i < m) (Q : Spec (CommRingCat.of (Cn i)))
    (hQ : (e i hi) Q = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x) :
    x ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalLocal R W w ν σ m Cn col NC e c ↔ Sum.inr c ∈ NC ∧ _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inr c) ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal := by
  change _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x ∈ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalOnCharts m Cn col NC e c ↔ _
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exceptionalOnCharts
  rw [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hNC, i', hi', Q', hQ', h'⟩
    exact ⟨hNC, _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chart_independent R W w ν σ e col NC hoi hov hcolC hovl x _ hNC i hi Q hQ i' hi' Q' hQ' h'⟩
  · rintro ⟨hNC, h⟩
    exact ⟨hNC, i, hi, Q, hQ, h⟩

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.localization_prime_of_specializes (i : ℕ) (x x' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (h : x' ⤳ x) (Q Q' : Spec (CommRingCat.of (Cn i)))
    (ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal ≃+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x)
    (hψ : ∀ a : Γ(W.variety.X, ⊤), ψ (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal)
          (algebraMap Γ(W.variety.X, ⊤) (Cn i) a)) =
        ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j).appTop ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.germ ⊤ x trivial).hom a)
    (ψ' : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal ≃+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x')
    (hψ' : ∀ a : Γ(W.variety.X, ⊤), ψ' (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal)
          (algebraMap Γ(W.variety.X, ⊤) (Cn i) a)) =
        ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j).appTop ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.germ ⊤ x' trivial).hom a) :
    ((IsLocalRing.maximalIdeal ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x')).comap
      ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalkSpecializes h).hom).comap
      ((ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x).comp
        (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal))) = (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal := by
  rw [Ideal.comap_comap]
  have he : ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalkSpecializes h).hom.comp
      ((ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x).comp
        (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal))) =
      (ψ' : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x').comp
        (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal)) := by
    refine _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.ringHom_ext_of_eq_on_base (Cn i) _ _ (fun a => ?_) (fun a ha => _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.stalkEquiv_mem_nonZeroDivisors W i Q' ψ' a ha)
    change ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalkSpecializes h).hom (ψ (algebraMap (CommRingCat.of (Cn i))
      (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal) (algebraMap Γ(W.variety.X, ⊤) (Cn i) a))) =
      ψ' (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal)
        (algebraMap Γ(W.variety.X, ⊤) (Cn i) a))
    refine (congrArg ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalkSpecializes h).hom (hψ a)).trans
      (Eq.trans ?_ (hψ' a).symm)
    have hg : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.germ ⊤ x trivial ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalkSpecializes h =
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.germ ⊤ x' trivial :=
      TopCat.Presheaf.germ_stalkSpecializes _ _ h
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Category.assoc, hg]
  rw [he]
  exact _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_maximalIdeal_comp_localization (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal ψ'

end

end Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartColorIdeals
