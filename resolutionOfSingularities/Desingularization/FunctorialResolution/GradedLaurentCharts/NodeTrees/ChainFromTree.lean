import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ChainShape
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LeafBodies
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LevelInvariants
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NormalizedBlowupDomain
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeLevels
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ChainFromTree
universe u

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.algebraMap_ground_mem_range {k : Type u} [Field k] {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (c : k) :
    algebraMap k (FractionRing Γ(W.variety.X, ⊤)) c ∈ Set.range (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) :=
  ⟨((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.variety.s.appTop).hom c, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.fractionMap_algebraMap_ground {k : Type u} [Field k] {s : ℕ} {Y W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (hφ : ∀ x, φ (algebraMap Γ(W.variety.X, ⊤) _ x) = algebraMap Γ(Y.variety.X, ⊤) _ (b.morphism.appTop.hom x)) (c : k) :
    φ (algebraMap k (FractionRing Γ(W.variety.X, ⊤)) c) = algebraMap k (FractionRing Γ(Y.variety.X, ⊤)) c := by
  show φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseFieldToFunctionField W c) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseFieldToFunctionField Y c
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseFieldToFunctionField
  rw [RingHom.comp_apply, hφ, RingHom.comp_apply, ← b.comp_structureMorphism, Scheme.Hom.comp_appTop]
  rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.leafColumns_canonical_congr {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)]
    {r : ℕ} {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r}
    {col col' : ℕ ⊕ ℕ → List (FractionRing A)} {A' : Type u} [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
    (hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
    (P' : Ideal A') [P'.IsPrime] (a : A') (ha : a ∉ P') (φ₁ φ₂ : FractionRing A →+* FractionRing A')
    (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx ∅ N) (hN' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx ∅ N')
    (hcn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}) N N')
    (hb : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N col) (hb' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData Sj IW pw CI cidx N' col')
    (c : ℕ ⊕ ℕ) (hc : c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices cidx N.numGeneratorSets) {C₁ C₂ : Subalgebra A (FractionRing A)} (h₁ : C₁ = N.constants) (h₂ : C₂ = N'.constants) :
    _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (C₁ : Set (FractionRing A))) ∪ φ₂ '' (C₂ : Set (FractionRing A))))
        (φ₁ '' {g | g ∈ col c})).restrictScalars A')
      ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (C₁ : Set (FractionRing A))) ∪ φ₂ '' (C₂ : Set (FractionRing A))))
        (φ₂ '' {g | g ∈ col' c})).restrictScalars A') := by
  subst h₁ h₂
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.leafColumns_canonical hkA' P' a ha φ₁ φ₂ hN hN' hcn hb hb' c hc

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainDataAt_of_ingredients (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) (hT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ListTreeParentIndexing.{u}) (hP0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence.{u}) (hSq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsSquareList.{u})
    (hCo : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.PowerOfPiInTraceIdeal.{u}) (hStep : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariantStep.{u}) (hOv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeOverlapStep.{u}) (hCan : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonicalUnderBaseChange.{u})
    (hRoot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistRootChartNodes CI) (hLeaf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsLeafColumnGenerators.{u})
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (hMono : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone (CI k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞))
    (hWD : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartDataAt R W hW w 𝔞 (CI k s j R W)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainPresentationAt R W hW w 𝔞 (CI k s j R W) := by
  refine (hRoot k p s j R W hW w 𝔞 hWD).elim fun n h1 => h1.elim fun mc h2 => h2.elim fun gens h3 =>
    h3.elim fun par h4 => h4.elim fun r h5 => h5.elim fun cidx h6 => h6.elim fun L₀ h7 => ?_
  have hpre := h7.1
  have hroots := h7.2
  dsimp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsAdmissibleChainPrefix] at hpre
  set L0 := (List.range (mc n)).map L₀ with hL0
  refine (hT (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k Γ(W.variety.X, ⊤) r) L0 _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children).elim fun parT hTs => ?_
  have hpar : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsParentIndexing L0 parT := fun d => (hTs d).1
  have hsurj : ∀ d, ∀ j' < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d).length, ∀ l < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.children d (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d)[j']!).length,
      ∃ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 (d + 1)).length, parT d i = (j', l) := fun d => (hTs d).2
  have hlen : L0.length = mc n := by rw [hL0, List.length_map, List.length_range]
  have hget : ∀ i < mc n, L0[i]! = L₀ i := by
    intro i hi
    rw [hL0]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
  have hn0 : 0 < n := hpre.2.2.1
  have hkA := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.algebraMap_ground_mem_range W
  have hC0 : ∀ i < L0.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i = (L0[i]!).constants := by
    intro i hi; rw [hlen] at hi; rw [hget i hi]; exact ((hroots i hi i hi).1).symm
  have hpfx := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainChart_assembled_of_le hP0 n gens par parT L0
  have hchart := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainChart_assembled_treeLevel hP0 n gens par parT L0 hpar hC0
  have h0 : ∀ i < L0.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal (CI k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx Finset.univ L0[i]! := by
    intro i hi; rw [hlen] at hi; rw [hget i hi]; exact (hroots i hi i hi).2.2.1
  have hinv := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeInvariant_treeLevel (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal
    (CI k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx L0 parT hkA hSq hStep (hMono hpre.2.1)
    (fun C G g _ _ hC => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.integrallyClosedPrincipal_normalizedBlowup 𝔞 C G g hC) hpar h0
  have h0ov : ∀ i < L0.length, ∀ i' < L0.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap L0[i]! L0[i']! := by
    intro i hi i' hi'; rw [hlen] at hi hi'; rw [hget i hi, hget i' hi']; exact (hroots i hi i' hi').2.2.2.1
  have hov := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeOverlap_treeLevel (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal
    (CI k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx L0 parT hkA hSq hinv hOv hpar h0ov
  have hcanY : ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
      ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
      ∀ (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
        (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
        (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
        ∀ d, @_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsCanonicalList k _ Γ(W.variety.X, ⊤) _ _ _ r Γ(Y.variety.X, ⊤) _ hYd _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 d) := by
    intro Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
    have h0c : @_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsCanonicalList k _ Γ(W.variety.X, ⊤) _ _ _ r Γ(Y.variety.X, ⊤) _ hYd _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal φ₁ φ₂ L0 := by
      intro i hi i' hi'; rw [hlen] at hi hi'; rw [hget i hi, hget i' hi']
      exact (hroots i hi i' hi').2.2.2.2 Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
    exact @_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isCanonicalList_treeLevel k _ Γ(W.variety.X, ⊤) _ _ _ r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal _ (CI k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx L0 parT hkA hSq hinv Γ(Y.variety.X, ⊤) _ hYd _
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal _ φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.algebraMap_ground_mem_range Y) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.fractionMap_algebraMap_ground b₁ φ₁ hφ₁) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.fractionMap_algebraMap_ground b₂ φ₂ hφ₂) hCan hpar h0c
  have hinvL : ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal (CI k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx ∅ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r)[i]! := by
    intro i hi; have := hinv r i hi; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.levelDirections_self] at this; exact this
  have hex : ∀ i, ∃ col : ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤)), i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r).length →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.IsLeafColumnData (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal (CI k s j R W) cidx
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r)[i]! col := by
    intro i
    by_cases hi : i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r).length
    · exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_isLeafColumnData hLeaf hkA (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) _ (hinvL i hi)).elim fun col hc => ⟨col, fun _ => hc⟩
    · exact ⟨fun _ => [], fun h => absurd h hi⟩
  choose col hcol using hex
  have hs : ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r).length, ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r)[i]!).numGeneratorSets = ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r)[0]!).numGeneratorSets :=
    fun i hi => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.nodeOverlap_length_eq (hov r i hi 0 (by omega))
  have hlast : ∀ i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r).length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.SatisfiesLeafConditions (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal (CI k s j R W)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT) (n + r) i) (col i)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices cidx ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r)[0]!).numGeneratorSets) :=
    fun i hi => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.satisfiesLeafConditions_congr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.satisfiesLeafConditions_of_isLeafColumnData (hcol i hi)) (hchart r i hi).symm (by rw [hs i hi])
  refine ⟨n + r, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount n mc L0, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators n gens L0, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT, col, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.columnIndices cidx ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.treeLevel L0 r)[0]!).numGeneratorSets, ?_⟩
  dsimp only
  refine ⟨hpre.1, hpre.2.1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_lt mc L0 hn0]; exact hpre.2.2.2.1
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt gens L0 hn0 0]; exact hpre.2.2.2.2.1
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_lt n mc gens par parT L0 hlen hpre.2.2.2.2.2.1 hpar
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent_surjective n mc gens par parT L0 hlen hpre.2.2.2.2.2.2.1 hsurj
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_ne_nil_and_mem n mc gens par parT L0 _ _ _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx hSq hinv hchart hpfx hpre.2.2.2.2.2.2.2.1
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt gens L0 hn0 0]; exact hpre.2.2.2.2.2.2.2.2.1
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt gens L0 hn0 0]; exact hpre.2.2.2.2.2.2.2.2.2.1
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledGenerators_of_lt gens L0 hn0 0]; exact hpre.2.2.2.2.2.2.2.2.2.2.1
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_of_le n mc L0 hlen 1 hn0]
    intro i hi
    rw [hpfx 1 hn0 i]
    exact hpre.2.2.2.2.2.2.2.2.2.2.2.1 i hi
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pow_mem_span_assembledGenerators n mc gens par parT L0 _ _ _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx hSq hinv hchart hpfx hCo hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembled_overlap n mc gens par parT L0 _ _ _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx hSq hinv hchart hpfx hkA hOv hov
      hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · intro Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
    exact @_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembled_canonical k _ Γ(W.variety.X, ⊤) _ _ _ r n mc gens par parT L0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)
      (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal _ (CI k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx hSq hinv
      hchart hpfx hkA hCan Γ(Y.variety.X, ⊤) _ hYd _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal _ φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.algebraMap_ground_mem_range Y)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.fractionMap_algebraMap_ground b₁ φ₁ hφ₁) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.fractionMap_algebraMap_ground b₂ φ₂ hφ₂) (hcanY Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂)
      (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂)
  · intro i hi; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi; exact (hlast i hi).1
  · intro i hi; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi; exact (hlast i hi).2.1
  · intro i hi; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi; exact (hlast i hi).2.2.1
  · intro i hi; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi; exact (hlast i hi).2.2.2.1
  · intro i hi; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi; exact (hlast i hi).2.2.2.2
  · intro i hi i' hi' c hc
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi hi'
    rw [hchart r i hi, hchart r i' hi']
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.leafColumns_overlap (hinvL i hi) (hinvL i' hi') (hov r i hi i' hi') (hcol i hi) (hcol i' hi') c
      (by rw [hs i hi]; exact hc)
  · intro Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ i hi i' hi' c hc
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledChartCount_add] at hi hi'
    refine (hcanY Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ r i hi i' hi').elim fun a ha => ?_
    exact @_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.leafColumns_canonical_congr k _ Γ(W.variety.X, ⊤) _ _ _ r _ _ _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx _ _ _ _ Γ(Y.variety.X, ⊤) _ hYd _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.algebraMap_ground_mem_range Y)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal _ a ha.1 φ₁ φ₂ (hinvL i hi) (hinvL i' hi') ha.2 (hcol i hi) (hcol i' hi') c
      (by rw [hs i hi]; exact hc) _ _ (hchart r i hi) (hchart r i' hi')

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainData_of_ingredients (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartTreeAssembly CI := by
  intro hT hP0 _hTr hSq hCo hStep hOv hCan hRoot hLeaf hMono hWD k _ _ p _ _ s j R V ξ hξ
  refine (hWD k p s j R V ξ hξ).elim fun W h1 => h1.elim fun hW h2 => h2.elim fun hd h3 =>
    h3.elim fun a h4 => h4.elim fun w h5 => h5.elim fun hw h6 => h6.elim fun 𝔞 hWA => ?_
  exact ⟨W, hW, hd, a, w, hw, 𝔞, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainDataAt_of_ingredients CI hT hP0 hSq hCo hStep hOv hCan hRoot hLeaf p R W hW w 𝔞
    (hMono k s j R W hW 𝔞) hWA⟩

end

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chainData_of_ingredients (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartTreeAssembly CI := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.chainData_of_ingredients CI

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ChainFromTree
