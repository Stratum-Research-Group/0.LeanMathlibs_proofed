import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListLevels
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListSteps
universe u

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

section

variable (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
  (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList (hCL : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListExists.{u}) {b : ℕ} (hb : 2 ≤ b) {N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r}
    (hN : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList b N) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_spec b N (hCL k (FractionRing A) r N.chart N.exceptionalGenerators N.residual N.piCoefficient N.piExponent N.coordinateScales b hb hN.2.2.1)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.getD_mem_of_lt {α : Type*} (F : List α) (d : α) {l : ℕ} (hl : l < F.length) : F.getD l d ∈ F := by
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeInvariant_child (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (hCS : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariantStep.{u}) (hQ2a : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupChartStep.{u}) (hQ2b : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinksStep.{u}) (hmono : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone CI Dom)
    (hdom : ∀ (C : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A), g ≠ 0 → g ∈ G →
      Dom C → Dom (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g))
    {b : ℕ} (hb : 2 ≤ b) {N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r} (hN : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N)
    {L : List (FractionRing A × (Fin r → ℤ))} (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L) {l : ℕ} (hl : l < L.length) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx (b - 1) (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l) := by
  have h2a := hQ2a k A r hkA Sj IW pw CI Dom cidx b N hdom hb hN L hL l hl
  have hg := hL.2.1 _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.getD_mem_of_lt L (1, 0) hl)
  have hcol : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).chart (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).exceptionalGenerators (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).residual N.piCoefficient N.piExponent N.coordinateScales (b - 1) :=
    hg.2.elim fun hgR hgZ =>
      hCS k (FractionRing A) r N.chart N.exceptionalGenerators N.residual N.piCoefficient N.piExponent N.coordinateScales b hb hN.2.2.1 _ _ hg.1 hgR hgZ
  exact ⟨h2a.1, h2a.2, hcol, hQ2b k A r hkA Sj IW pw CI Dom cidx b N hmono hb hN L hL l hl h2a.1 h2a.2 hcol⟩

variable (b₀ : ℕ) (L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) (par : ℕ → ℕ → ℕ × ℕ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeInvariant_level (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (hCS : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariantStep.{u}) (hCL : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListExists.{u}) (hQ2a : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupChartStep.{u}) (hQ2b : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinksStep.{u})
    (hmono : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone CI Dom)
    (hdom : ∀ (C : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A), g ≠ 0 → g ∈ G →
      Dom C → Dom (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g))
    (hpar : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsParentMap b₀ L₀ par) (h0 : ∀ i < L₀.length, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b₀ L₀[i]!) :
    ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]! := by
  intro d
  induction d with
  | zero => intro i hi; exact h0 i hi
  | succ d ih =>
    intro i hi
    have hc := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_succ_eq_child hpar d i hi
    refine hc.elim fun hd hc' => ?_
    rw [hc'.2.2, show b₀ - (d + 1) = b₀ - d - 1 by omega]
    have hb : 2 ≤ b₀ - d := by omega
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeInvariant_child Sj IW pw CI Dom cidx hkA hCS hQ2a hQ2b hmono hdom hb (ih _ hc'.1)
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (ih _ hc'.1)) hc'.2.1

variable (hCL : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListExists.{u})
  (hinv : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!)

include hCL hinv in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeOverlap_level (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (hOv : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupOverlapStep.{u}) (hpar : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsParentMap b₀ L₀ par)
    (h0 : ∀ i < L₀.length, ∀ i' < L₀.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap L₀[i]!.toInversionNode L₀[i']!.toInversionNode) :
    ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length, ∀ i' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!.toInversionNode (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!.toInversionNode := by
  intro d
  induction d with
  | zero => exact h0
  | succ d ih =>
    intro i hi i' hi'
    have hc := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_succ_eq_child hpar d i hi
    have hc2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_succ_eq_child hpar d i' hi'
    refine hc.elim fun hd hc' => hc2.elim fun _ hc2' => ?_
    rw [hc'.2.2, hc2'.2.2]
    have hb : 2 ≤ b₀ - d := by omega
    exact (hOv k A r hkA Sj IW pw CI Dom cidx (b₀ - d) _ _ hb (hinv d _ hc'.1) (hinv d _ hc2'.1)
      (ih _ hc'.1 _ hc2'.1) _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d _ hc'.1))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d _ hc2'.1))).2 _ hc'.2.1 _ hc2'.2.1

include hCL hinv in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_span_eq (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (hOv : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupOverlapStep.{u})
    (hov : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length, ∀ i' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!.toInversionNode (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!.toInversionNode)
    (d : ℕ) (hd : d + 1 < b₀) (i : ℕ) (hi : i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length) (i' : ℕ) (hi' : i' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length) :
    Submodule.span (Algebra.adjoin A (((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!.baseSubalgebra : Set (FractionRing A)) ∪ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!.baseSubalgebra))
        {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!)} =
      Submodule.span (Algebra.adjoin A (((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!.baseSubalgebra : Set (FractionRing A)) ∪ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!.baseSubalgebra))
        {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!)} := by
  have hb : 2 ≤ b₀ - d := by omega
  exact (hOv k A r hkA Sj IW pw CI Dom cidx (b₀ - d) _ _ hb (hinv d _ hi) (hinv d _ hi') (hov d _ hi _ hi') _ _
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d _ hi)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d _ hi'))).1

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsCanonicalLevel (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')] (P' : Ideal A')
    (φ₁ φ₂ : FractionRing A →+* FractionRing A') (L : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)) : Prop :=
  ∀ i < L.length, ∀ i' < L.length, ∃ a : A', a ∉ P' ∧
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹})
      L[i]!.toInversionNode L[i']!.toInversionNode

variable (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')] (P' : Ideal A') [P'.IsPrime]
  (b₁ b₂ : A →+* A') (hb₁ : b₁.Smooth) (hb₂ : b₂.Smooth) (φ₁ φ₂ : FractionRing A →+* FractionRing A')
  (hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
  (hφb₁ : ∀ x, φ₁ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b₁ x))
  (hφb₂ : ∀ x, φ₂ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b₂ x))
  (hφ₁ : ∀ c : k, φ₁ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
  (hφ₂ : ∀ c : k, φ₂ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)

include hCL hinv hkA' hb₁ hb₂ hφb₁ hφb₂ hφ₁ hφ₂ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.isCanonicalLevel_level (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (hCan : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupCanonicalStep.{u}) (hpar : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsParentMap b₀ L₀ par) (h0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsCanonicalLevel A' P' φ₁ φ₂ L₀) :
    ∀ d, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsCanonicalLevel A' P' φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d) := by
  intro d
  induction d with
  | zero => exact h0
  | succ d ih =>
    intro i hi i' hi'
    have hc := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_succ_eq_child hpar d i hi
    have hc2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_succ_eq_child hpar d i' hi'
    refine hc.elim fun hd hc' => hc2.elim fun _ hc2' => ?_
    refine (ih _ hc'.1 _ hc2'.1).elim fun a ha => ⟨a, ha.1, ?_⟩
    rw [hc'.2.2, hc2'.2.2]
    have hb : 2 ≤ b₀ - d := by omega
    exact (hCan k A r hkA Sj IW pw CI Dom cidx (b₀ - d) A' P' hkA' b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφb₁ hφb₂ hφ₁ hφ₂ a ha.1
      _ _ hb (hinv d _ hc'.1) (hinv d _ hc2'.1) ha.2 _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d _ hc'.1))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d _ hc2'.1))).2 _ hc'.2.1 _ hc2'.2.1

include hCL hinv hkA' hb₁ hb₂ hφb₁ hφb₂ hφ₁ hφ₂ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_agreeNear (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (hCan : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupCanonicalStep.{u}) (d : ℕ) (hd : d + 1 < b₀) (hcan : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsCanonicalLevel A' P' φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d))
    (i : ℕ) (hi : i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length) (i' : ℕ) (hi' : i' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length) :
    _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!.baseSubalgebra : Set (FractionRing A))) ∪
          φ₂ '' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!.baseSubalgebra : Set (FractionRing A))))
        (φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!)})).restrictScalars A')
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!.baseSubalgebra : Set (FractionRing A))) ∪
          φ₂ '' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!.baseSubalgebra : Set (FractionRing A))))
        (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!.coordinateScales (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList (b₀ - d) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i']!)})).restrictScalars A') := by
  have hb : 2 ≤ b₀ - d := by omega
  refine (hcan _ hi _ hi').elim fun a ha => ?_
  exact (hCan k A r hkA Sj IW pw CI Dom cidx (b₀ - d) A' P' hkA' b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφb₁ hφb₂ hφ₁ hφ₂ a ha.1
      _ _ hb (hinv d _ hi) (hinv d _ hi') ha.2 _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d _ hi))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreList_isCentreList Sj IW pw CI Dom cidx hCL hb (hinv d _ hi'))).1

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListSteps
