import Desingularization.FunctorialResolution.BlowupTowerSchemes.SpecFractionRing
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevels
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.LevelSequences
open AlgebraicGeometry CategoryTheory

universe u

section

variable {A : Type u} [CommRing A]

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.initialLevel (A : Type u) [CommRing A] : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A where
  scheme := Spec (CommRingCat.of A)
  quasiSeparatedSpace := inferInstance
  numCharts := 1
  cover := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.reindexCover (_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.chartsOfSpec A) (fun _ => PUnit.unit) (fun _ => ⟨⟨⟨0, Nat.one_pos⟩⟩, rfl⟩)
  toSpec := 𝟙 _

section

variable (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ)
  (C : ℕ → ℕ → Subalgebra A (FractionRing A))

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep (t : ℕ) (L : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.LevelBlowup L :=
  if h : ∃ N : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.LevelBlowup L, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsChartBlowupStep mc gens par C t L N then h.choose else ⟨L, 𝟙 _, ⊥⟩

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isChartBlowupStep_chosenStep (t : ℕ) (L : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A) (h : ∃ N : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.LevelBlowup L, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsChartBlowupStep mc gens par C t L N) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsChartBlowupStep mc gens par C t L (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C t L) := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep
  rw [dif_pos h]
  exact h.choose_spec

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq : ℕ → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.ChartedLevel A
  | 0 => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.initialLevel A
  | t + 1 => (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C t (levelSeq t)).nextLevel

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq_succ (t : ℕ) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq mc gens par C (t + 1) = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C t (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq mc gens par C t)).nextLevel := rfl

end

section

variable (k : Type u) [Field k] [PerfectField k] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A] (n : ℕ)
  (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ)
  (C : ℕ → ℕ → Subalgebra A (FractionRing A))
  (hC0 : ∀ i, C 0 i = ⊥)
  (hrec : ∀ t i, C (t + 1) i = _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C t (par t i).1 : Set (FractionRing A)) {g | g ∈ gens t (par t i).1}
      ((gens t (par t i).1).getD (par t i).2 1))
  (hmc0 : mc 0 = 1)
  (hpar : ∀ t < n, ∀ i < mc (t + 1), (par t i).1 < mc t ∧ (par t i).2 < (gens t (par t i).1).length)
  (hsurj : ∀ t < n, ∀ i < mc t, ∀ l < (gens t i).length, ∃ i' < mc (t + 1), par t i' = (i, l))
  (hgens : ∀ t < n, ∀ i < mc t, gens t i ≠ [] ∧ ∀ g ∈ gens t i, g ∈ C t i ∧ g ∈ nonZeroDivisors (FractionRing A))
  (hov : ∀ t < n, ∀ i < mc t, ∀ i' < mc t,
      Submodule.span (Algebra.adjoin A ((C t i : Set (FractionRing A)) ∪ C t i')) {g | g ∈ gens t i} =
        Submodule.span (Algebra.adjoin A ((C t i : Set (FractionRing A)) ∪ C t i')) {g | g ∈ gens t i'})

include hC0 hmc0 in
theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isLevelOf_initialLevel : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsLevelOf mc C 0 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.initialLevel A) :=
  ⟨hmc0.symm, fun i _ => (hC0 i).symm, Category.comp_id _⟩

include k hC0 hrec hmc0 hpar hsurj hgens hov in
theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isLevelOf_levelSeq : ∀ t ≤ n, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsLevelOf mc C t (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq mc gens par C t) := by
  intro t
  induction t with
  | zero => exact fun _ => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isLevelOf_initialLevel mc C hC0 hmc0
  | succ t ih =>
    intro ht
    have htn : t < n := Nat.lt_of_succ_le ht
    have h := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.exists_isChartBlowupStep k mc gens par C t (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq mc gens par C t) (ih htn.le) (hrec t) (hpar t htn) (hsurj t htn)
      (hgens t htn) (hov t htn)
    exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isChartBlowupStep_chosenStep mc gens par C t _ h).1

include k hC0 hrec hmc0 hpar hsurj hgens hov in
theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isChartBlowupStep_levelSeq (t : ℕ) (ht : t < n) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.IsChartBlowupStep mc gens par C t (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq mc gens par C t) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.chosenStep mc gens par C t (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq mc gens par C t)) :=
  _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isChartBlowupStep_chosenStep mc gens par C t _ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.exists_isChartBlowupStep k mc gens par C t (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.levelSeq mc gens par C t)
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.isLevelOf_levelSeq k n mc gens par C hC0 hrec hmc0 hpar hsurj hgens hov t ht.le) (hrec t) (hpar t ht) (hsurj t ht)
    (hgens t ht) (hov t ht))

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.BlowupChartGluing.LevelSequences
