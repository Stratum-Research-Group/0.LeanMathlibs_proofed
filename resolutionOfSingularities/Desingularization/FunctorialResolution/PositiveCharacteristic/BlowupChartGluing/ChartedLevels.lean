import Desingularization.FunctorialResolution.BlowupTowerSchemes.ChainExistence
import Desingularization.FunctorialResolution.BlowupTowerSchemes.FractionFieldAffineCover.FractionFieldAffineCover
import Desingularization.FunctorialResolution.BlowupTowerSchemes.RefiningCharts
import Desingularization.FunctorialResolution.BlowupTowerSchemes.SpecFractionRing
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevels
open AlgebraicGeometry CategoryTheory

universe u

section

variable {A : Type u} [CommRing A]

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.reindexCover {S : Scheme.{u}} {ι ι' : Type u} (D : _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.FractionFieldAffineCover A S ι) (f : ι' → ι) (hf : Function.Surjective f) :
    _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.FractionFieldAffineCover A S ι' where
  genericPoint := D.genericPoint
  chartOpen := fun i => D.chartOpen (f i)
  ring := fun i => D.ring (f i)
  iSup_chartOpen := by
    rw [eq_top_iff, ← D.iSup_chartOpen]
    refine iSup_le fun i => ?_
    obtain ⟨i', rfl⟩ := hf i
    exact le_iSup (fun j => (D.chartOpen (f j) : S.Opens)) i'
  preimage_chartOpen := fun i => D.preimage_chartOpen (f i)
  inj := fun i => D.inj (f i)
  mem_ring_iff := fun i => D.mem_ring_iff (f i)
  ring_fg := fun i => D.ring_fg (f i)

structure _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel (A : Type u) [CommRing A] where
  scheme : Scheme.{u}
  quasiSeparatedSpace : QuasiSeparatedSpace scheme
  numCharts : ℕ
  cover : _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.FractionFieldAffineCover A scheme (ULift.{u} (Fin numCharts))
  toSpec : scheme ⟶ Spec (CommRingCat.of A)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsLevelOf (mc : ℕ → ℕ) (C : ℕ → ℕ → Subalgebra A (FractionRing A)) (t : ℕ) (L : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A) : Prop :=
  L.numCharts = mc t ∧ (∀ i (hi : i < L.numCharts), L.cover.ring ⟨⟨i, hi⟩⟩ = C t i) ∧ L.cover.genericPoint ≫ L.toSpec = _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.specFractionRingToSpec A

structure _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.LevelBlowup (L : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A) where
  nextLevel : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A
  proj : nextLevel.scheme ⟶ L.scheme
  center : L.scheme.IdealSheafData

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsChartBlowupStep (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ)
    (C : ℕ → ℕ → Subalgebra A (FractionRing A)) (t : ℕ) (L : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A) (N : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.LevelBlowup L) : Prop :=
  _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsLevelOf mc C (t + 1) N.nextLevel ∧ N.nextLevel.toSpec = N.proj ≫ L.toSpec ∧ N.nextLevel.cover.genericPoint ≫ N.proj = L.cover.genericPoint ∧ _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup N.proj N.center ∧
  (∀ i (hi : i < L.numCharts), N.center.ideal (L.cover.chartOpen ⟨⟨i, hi⟩⟩) =
    Ideal.span (_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.genericSection L.cover.genericPoint (L.cover.chartOpen ⟨⟨i, hi⟩⟩) (L.cover.preimage_chartOpen _) ⁻¹' {g | g ∈ gens t i})) ∧
  ∀ i (hi : i < N.nextLevel.numCharts), ∃ hp : (par t i).1 < L.numCharts,
    (N.nextLevel.cover.chartOpen ⟨⟨i, hi⟩⟩ : N.nextLevel.scheme.Opens) ≤ N.proj ⁻¹ᵁ (L.cover.chartOpen ⟨⟨(par t i).1, hp⟩⟩ : L.scheme.Opens)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.range_list_get_eq (l : List (FractionRing A)) : Set.range l.get = {g | g ∈ l} := by
  ext g
  simp only [Set.mem_range]
  exact List.mem_iff_get.symm

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.sigma_mk_eq_of_eq (L : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A) (n : ULift.{u} (Fin L.numCharts) → ℕ) (j l : ℕ) (hj : j < L.numCharts) (hl : l < n ⟨⟨j, hj⟩⟩) :
    ∀ (p : ℕ × ℕ) (h1 : p.1 < L.numCharts) (h2 : p.2 < n ⟨⟨p.1, h1⟩⟩), p = (j, l) →
      (⟨⟨⟨p.1, h1⟩⟩, ⟨p.2, h2⟩⟩ : Σ i : ULift.{u} (Fin L.numCharts), Fin (n i)) = ⟨⟨⟨j, hj⟩⟩, ⟨l, hl⟩⟩ := by
  rintro p h1 h2 rfl
  rfl

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.exists_isChartBlowupStep (k : Type u) [Field k] [PerfectField k] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ)
    (C : ℕ → ℕ → Subalgebra A (FractionRing A)) (t : ℕ) (L : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A) (hL : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsLevelOf mc C t L)
    (hrec : ∀ i, C (t + 1) i = _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C t (par t i).1 : Set (FractionRing A)) {g | g ∈ gens t (par t i).1}
      ((gens t (par t i).1).getD (par t i).2 1))
    (hpar : ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length)
    (hsurj : ∀ i < mc t, ∀ l < (gens t i).length, ∃ i' < mc (t + 1), par t i' = (i, l))
    (hgens : ∀ i < mc t, gens t i ≠ [] ∧ ∀ g ∈ gens t i, g ∈ C t i ∧ g ∈ nonZeroDivisors (FractionRing A))
    (hov : ∀ i < mc t, ∀ i' < mc t,
      Submodule.span (Algebra.adjoin A ((C t i : Set (FractionRing A)) ∪ C t i')) {g | g ∈ gens t i} =
        Submodule.span (Algebra.adjoin A ((C t i : Set (FractionRing A)) ∪ C t i')) {g | g ∈ gens t i'}) :
    ∃ N : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.LevelBlowup L, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsChartBlowupStep mc gens par C t L N := by
  have hm : L.numCharts = mc t := hL.1
  have hR := hL.2.1
  have hη := hL.2.2
  have := L.quasiSeparatedSpace
  let n : ULift.{u} (Fin L.numCharts) → ℕ := fun i => (gens t i.down.val).length
  let G : ∀ i, Fin (n i) → FractionRing A := fun i => (gens t i.down.val).get
  have hi' : ∀ i : ULift.{u} (Fin L.numCharts), i.down.val < mc t := fun i => hm ▸ i.down.2
  have hRi : ∀ i : ULift.{u} (Fin L.numCharts), L.cover.ring i = C t i.down.val := fun i => hR i.down.val i.down.2
  have hrg : ∀ i, Set.range (G i) = {g | g ∈ gens t i.down.val} := fun i => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.range_list_get_eq _
  have hn : ∀ i, 0 < n i := fun i => List.length_pos_of_ne_nil (hgens _ (hi' i)).1
  have hG : ∀ i l, G i l ∈ L.cover.ring i := fun i l => by
    rw [hRi]; exact ((hgens _ (hi' i)).2 _ (List.get_mem _ _)).1
  have hGn : ∀ i l, G i l ∈ nonZeroDivisors (FractionRing A) := fun i l =>
    ((hgens _ (hi' i)).2 _ (List.get_mem _ _)).2
  have hc : ∀ i j, Submodule.span (Algebra.adjoin A ((L.cover.ring i : Set (FractionRing A)) ∪ L.cover.ring j)) (Set.range (G i)) =
      Submodule.span (Algebra.adjoin A ((L.cover.ring i : Set (FractionRing A)) ∪ L.cover.ring j)) (Set.range (G j)) := by
    intro i j
    rw [hRi, hRi, hrg, hrg]
    exact hov _ (hi' i) _ (hi' j)
  obtain ⟨I, hI, S', π, D', hqs, hnbl, hη', hR', hU'⟩ := _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.exists_normalizedBlowup_refining_charts k L.cover n hn G hG hGn hc
  have hp1 : ∀ i : ULift.{u} (Fin (mc (t + 1))), (par t i.down.val).1 < L.numCharts := fun i => by
    rw [hm]; exact (hpar _ i.down.2).1
  let f : ULift.{u} (Fin (mc (t + 1))) → (Σ i : ULift.{u} (Fin L.numCharts), Fin (n i)) := fun i =>
    ⟨⟨⟨(par t i.down.val).1, hp1 i⟩⟩, ⟨(par t i.down.val).2, (hpar _ i.down.2).2⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨⟨⟨j, hj⟩⟩, ⟨l, hl⟩⟩
    obtain ⟨i', hi'', hp⟩ := hsurj j (hm ▸ hj) l hl
    exact ⟨⟨⟨i', hi''⟩⟩, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.sigma_mk_eq_of_eq L n j l hj hl _ _ _ hp⟩
  refine ⟨⟨⟨S', hqs, mc (t + 1), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.reindexCover D' f hf, π ≫ L.toSpec⟩, π, I⟩, ⟨rfl, ?_, ?_⟩, rfl, hη', hnbl, ?_, ?_⟩
  · intro i hi
    show D'.ring (f ⟨⟨i, hi⟩⟩) = C (t + 1) i
    have e1 : (L.cover.ring (f ⟨⟨i, hi⟩⟩).1 : Set (FractionRing A)) = C t (par t i).1 := by rw [hRi]
    have e2 : Set.range (G (f ⟨⟨i, hi⟩⟩).1) = {g | g ∈ gens t (par t i).1} := hrg _
    have e3 : G (f ⟨⟨i, hi⟩⟩).1 (f ⟨⟨i, hi⟩⟩).2 = (gens t (par t i).1).getD (par t i).2 1 := by
      rw [List.getD_eq_getElem _ _ (hpar i hi).2]
      rfl
    rw [hR', hrec i, e1, e2, e3]
  · show D'.genericPoint ≫ π ≫ L.toSpec = _root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.specFractionRingToSpec A
    rw [← Category.assoc, hη', hη]
  · intro i hi
    rw [hI, hrg]
  · intro i hi
    exact ⟨hp1 ⟨⟨i, hi⟩⟩, hU' (f ⟨⟨i, hi⟩⟩)⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevels
