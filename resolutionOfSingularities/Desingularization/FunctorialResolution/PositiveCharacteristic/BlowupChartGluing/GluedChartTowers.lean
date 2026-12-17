import Desingularization.FunctorialResolution.BlowupTowerSchemes.ChartEmbedding
import Desingularization.FunctorialResolution.BlowupTowerSchemes.ChartGluing
import Desingularization.FunctorialResolution.BlowupTowerSchemes.FractionFieldAffineCover.FractionFieldAffineCover
import Desingularization.FunctorialResolution.BlowupTowerSchemes.SpecFractionRing
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevels
import Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.LevelSequences
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.CompositionAndGluingConditions
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.GluedChartTowers
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.exists_glued_chart_tower_explicit (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [IsReduced A] [Algebra k A]
    [Algebra.FiniteType k A] (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ)
    (C : ℕ → ℕ → Subalgebra A (FractionRing A))
    (hC0 : ∀ i, C 0 i = ⊥)
    (hrec : ∀ t i, C (t + 1) i = _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C t (par t i).1 : Set (FractionRing A)) {g | g ∈ gens t (par t i).1}
      ((gens t (par t i).1).getD (par t i).2 1))
    (hn0 : 0 < n) (hmc0 : mc 0 = 1)
    (hpar : ∀ t < n, ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length)
    (hsurj : ∀ t < n, ∀ i < mc t, ∀ l < (gens t i).length, ∃ i' < mc (t + 1), par t i' = (i, l))
    (hgens : ∀ t < n, ∀ i < mc t, gens t i ≠ [] ∧ ∀ g ∈ gens t i, g ∈ C t i ∧ g ∈ nonZeroDivisors (FractionRing A))
    (hA : ∀ g ∈ gens 0 0, ∃ a : A, algebraMap A (FractionRing A) a = g)
    (hov : ∀ t < n, ∀ i < mc t, ∀ i' < mc t,
      Submodule.span (Algebra.adjoin A ((C t i : Set (FractionRing A)) ∪ C t i')) {g | g ∈ gens t i} =
        Submodule.span (Algebra.adjoin A ((C t i : Set (FractionRing A)) ∪ C t i')) {g | g ∈ gens t i'})
    (hmc : ∀ t, n < t → mc t = 0) :
    ∃ (X : ℕ → Scheme.{u}) (πs : ∀ t, X (t + 1) ⟶ X t) (nn : ∀ t, (X t).IdealSheafData)
      (e : ∀ t i, i < mc t → (Spec (CommRingCat.of (C t i)) ⟶ X t)) (q : ∀ t, X t ⟶ Spec (CommRingCat.of A)),
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsGluedChartTower n mc gens par C X πs nn e q := by
  let S := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq mc gens par C
  have hinv := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isLevelOf_levelSeq k n mc gens par C hC0 hrec hmc0 hpar hsurj hgens hov
  have hok := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isChartBlowupStep_levelSeq k n mc gens par C hC0 hrec hmc0 hpar hsurj hgens hov
  have hlt : ∀ t i, i < mc t → i < (S t).numCharts := fun t i hi => by
    by_cases ht : t ≤ n
    · rw [(hinv t ht).1]; exact hi
    · rw [hmc t (by omega)] at hi; exact absurd hi (Nat.not_lt_zero _)
  have hRt : ∀ t i (hi : i < mc t), (S t).cover.ring ⟨⟨i, hlt t i hi⟩⟩ = C t i := fun t i hi => by
    by_cases ht : t ≤ n
    · exact (hinv t ht).2.1 i _
    · rw [hmc t (by omega)] at hi; exact absurd hi (Nat.not_lt_zero _)
  have hrange : ∀ t i (hi : i < mc t) x, x ∈ C t i ↔
      ∃ y, _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.genericSection (S t).cover.genericPoint ((S t).cover.chartOpen ⟨⟨i, hlt t i hi⟩⟩) ((S t).cover.preimage_chartOpen _) y = x :=
    fun t i hi x => by rw [← hRt t i hi]; exact (S t).cover.mem_ring_iff _ x
  let E : ∀ t i (hi : i < mc t), Spec (CommRingCat.of (C t i)) ⟶ (S t).scheme := fun t i hi =>
    _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.chartEmbedding (S t).cover.genericPoint ((S t).cover.chartOpen ⟨⟨i, hlt t i hi⟩⟩) ((S t).cover.preimage_chartOpen _) (C t i) ((S t).cover.inj _) (hrange t i hi)
  refine ⟨fun t => (S t).scheme, fun t => (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C t (S t)).proj, fun t => (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C t (S t)).center, E,
    fun t => (S t).toSpec, ?_, ?_, ?_⟩
  · have h0 := hok 0 hn0
    let π0 : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C 0 (S 0)).nextLevel.scheme ⟶ Spec (CommRingCat.of A) := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C 0 (S 0)).proj
    have hq : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C 0 (S 0)).nextLevel.toSpec = π0 := h0.2.1.trans (Category.comp_id π0)
    show _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C 0 (S 0)).nextLevel.toSpec _
    rw [hq]
    have hI := h0.2.2.2.2.1 0 Nat.one_pos
    let c : {a : A // algebraMap A (FractionRing A) a ∈ gens 0 0} → A := Subtype.val
    have hset : Set.range (fun l => algebraMap A (FractionRing A) (c l)) = {g | g ∈ gens 0 0} := by
      ext g
      constructor
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ha
      · intro hg
        obtain ⟨a, rfl⟩ := hA g hg
        exact ⟨⟨a, hg⟩, rfl⟩
    let I0 : (Spec (CommRingCat.of A)).IdealSheafData := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C 0 (S 0)).center
    have hI' : I0.ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span (_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.genericSection (_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.specFractionRingToSpec A) ⊤ _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.preimage_top_specFractionRingToSpec ⁻¹' Set.range (fun l => algebraMap A (FractionRing A) (c l))) := by
      rw [hset]
      exact hI
    rw [show {a : A | algebraMap A (FractionRing A) a ∈ gens 0 0} = Set.range c from
      Subtype.range_coe_subtype.symm, ← _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.eq_specIdealSheaf_span c _ hI']
    exact h0.2.2.2.1
  · intro t _ ht
    refine ⟨fun i hi => by show IsOpenImmersion (_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.chartEmbedding _ _ _ _ _ _); infer_instance, ?_, ?_⟩
    · intro x
      have hx : x ∈ (⊤ : (S t).scheme.Opens) := trivial
      rw [← (S t).cover.iSup_chartOpen] at hx
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      refine ⟨j.down.val, by rw [← (hinv t ht).1]; exact j.down.2, ?_⟩
      show x ∈ Set.range (_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.chartEmbedding _ _ _ _ _ _).base
      rw [_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.range_chartEmbedding]
      exact hj
    · intro i hi
      exact _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.chartEmbedding_comp_eq_specMap _ _ (hinv t ht).2.2 _ _ _ _ _
  · intro t _ ht
    have h := hok t ht
    refine ⟨h.2.2.2.1, h.2.1.symm, ?_, ?_⟩
    · intro i hi
      show (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C t (S t)).center.comap (_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.chartEmbedding _ _ _ _ _ _) = _
      rw [_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.comap_chartEmbedding, h.2.2.2.2.1 i (hlt t i hi), _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.map_chartRingEquiv_span_preimage]
    · intro i hi
      have hp : (par t i).1 < mc t := (hpar t ht i hi).1
      have hle : C t (par t i).1 ≤ C (t + 1) i := by
        rw [hrec t i]
        exact _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.le_normalizedBlowupChart _ _ _
      refine ⟨hle, hp, ?_⟩
      have hU := (h.2.2.2.2.2 i (hlt (t + 1) i hi)).snd
      exact _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.chartEmbedding_comp _ _ _ h.2.2.1 _ _ hU _ _ _ _ _ _ _ _ hle

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.exists_glued_chart_tower : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ChartTowerGluingExists.{u} := by
  intro k _ _ A _ _ _ _ n mc gens par C hC0 hrec hn0 hmc0 hpar hsurj hgens hA hov
  have htr : ∀ t ≤ n, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc t = mc t := fun t h => if_pos h
  exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.exists_glued_chart_tower_explicit k A n (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount n mc) gens par C hC0 hrec hn0 (by rw [htr 0 (Nat.zero_le _)]; exact hmc0)
    (fun t ht i hi => by rw [htr t ht.le]; exact hpar t ht i (by rwa [htr (t + 1) ht] at hi))
    (fun t ht i hi l hl => by
      obtain ⟨i', hi', hp⟩ := hsurj t ht i (by rwa [htr t ht.le] at hi) l hl
      exact ⟨i', by rw [htr (t + 1) ht]; exact hi', hp⟩)
    (fun t ht i hi => hgens t ht i (by rwa [htr t ht.le] at hi)) hA
    (fun t ht i hi i' hi' => hov t ht i (by rwa [htr t ht.le] at hi) i' (by rwa [htr t ht.le] at hi'))
    (fun t ht => if_neg (by omega))

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.GluedChartTowers
