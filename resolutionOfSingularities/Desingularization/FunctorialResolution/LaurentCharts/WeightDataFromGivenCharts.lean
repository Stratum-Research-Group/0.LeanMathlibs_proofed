import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainChartCongruence
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.ChainFromTree
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NormalizedBlowupDomain
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.TreeLevels
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.ParentIndexing
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListClosure
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListLevels
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListOverlaps
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListSteps
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightDataFromGivenCharts
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedChartData_of_laurentChartData_of_steps : _root_.Desingularization.FunctorialResolution.LaurentCharts.IteratedChartDataOfLaurentChartDataFromSteps.{u} := by
  intro hCS hCE hCL hQ2a hQ2b hCo hOv hBS hCan hNorm hRoot k _ _ p _ _ s j R W w G
  intro C hY
  haveI := G.isDomain
  haveI := G.isAffine
  refine hY.elim fun n h1 => h1.elim fun mc h2 => h2.elim fun gens h3 => h3.elim fun par h4 =>
    h4.elim fun Rg h5 => h5.elim fun cπ h6 => h6.elim fun nπ h7 => h7.elim fun τ h8 => ?_
  have hcore := h8.1
  have hper := h8.2
  have hper' : ∀ i < mc n, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) =
        (fun x => single 0 x) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i : Set (FractionRing Γ(W.variety.X, ⊤))) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLaurentChartInvariant (Rg i) (cπ i) (nπ i) (τ i) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Rg i) ≤ Rg i :=
    fun i hi => ⟨(hper i hi).1, (hper i hi).2.1, hNorm _ _ C k (Rg i) (τ i) (hper i hi).2.2.1⟩
  refine (hRoot k s j R W G.isAffine w G.baseIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W) n mc gens par G.rank G.componentIndex Rg cπ nπ τ hcore hper').elim
    fun b₀ hb => ?_
  have hpre := hb.1
  have hroots := hb.2
  dsimp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsAdmissibleChainPrefix] at hpre
  set L0 := (List.range (mc n)).map
    (fun i => _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i) (Rg i) (cπ i) (nπ i) (τ i)) with hL0
  refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_parent_indexing (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k Γ(W.variety.X, ⊤) G.rank) L0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀)).elim fun parT hTs => ?_
  have hpar : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsParentMap b₀ L0 parT := fun d => (hTs d).1
  have hsurj : ∀ d, ∀ j' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d).length, ∀ l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.children b₀ d (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d)[j']!).length,
      ∃ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 (d + 1)).length, parT d i = (j', l) := fun d => (hTs d).2
  have hlen : L0.length = mc n := by rw [hL0, List.length_map, List.length_range]
  have hget : ∀ i < mc n, L0[i]! = _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i) (Rg i) (cπ i) (nπ i) (τ i) := by
    intro i hi
    rw [hL0]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
  have hn0 : 0 < n := hpre.2.2.1
  have hkA := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.algebraMap_ground_mem_range W
  have hC0 : ∀ i < L0.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i = (L0[i]!).baseSubalgebra := by
    intro i hi; rw [hlen] at hi; rw [hget i hi]; rfl
  have hpfx := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.chainChart_prefix _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chainChart_congr n b₀ gens par parT L0
  have hchart := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.chainChart_level _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.chainChart_congr n b₀ gens par parT L0 hpar hC0
  have h0 : ∀ i < L0.length, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W G.isAffine w).asIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart G.baseIdeal) G.componentIndex b₀ L0[i]! := by
    intro i hi; rw [hlen] at hi; rw [hget i hi]; exact (hroots i hi i hi).1
  have hmono := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.color_ideal_monotone k s j R W G.isAffine G.baseIdeal hpre.2.1
  have hinv := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeInvariant_level (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W G.isAffine w).asIdeal
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart G.baseIdeal) G.componentIndex b₀ L0 parT hkA hCS hCL hQ2a hQ2b hmono
    (fun C G' g _ _ hC => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.integrallyClosedPrincipal_normalizedBlowup G.baseIdeal C G' g hC) hpar h0
  have h0ov : ∀ i < L0.length, ∀ i' < L0.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap L0[i]!.toInversionNode L0[i']!.toInversionNode := by
    intro i hi i' hi'; rw [hlen] at hi hi'; rw [hget i hi, hget i' hi']; exact (hroots i hi i' hi').2.1
  have hov := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeOverlap_level (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W G.isAffine w).asIdeal
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart G.baseIdeal) G.componentIndex b₀ L0 parT hCL hinv hkA hOv hpar h0ov
  have hsm : ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine Y.variety.X → ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b.morphism.appTop.hom.Smooth := by
    intro Y hY b
    haveI := hY
    haveI := G.isAffine
    exact HasRingHomProperty.appTop @Smooth b.morphism b.smooth
  have hcanY : ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
      ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
      ∀ (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
        (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
        (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
        ∀ d, @_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsCanonicalLevel k _ Γ(W.variety.X, ⊤) _ _ _ G.rank Γ(Y.variety.X, ⊤) _ hYd _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal φ₁ φ₂
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 d) := by
    intro Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
    haveI := hYd
    have h0c : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsCanonicalLevel Γ(Y.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal φ₁ φ₂ L0 := by
      intro i hi i' hi'; rw [hlen] at hi hi'; rw [hget i hi, hget i' hi']
      exact (hroots i hi i' hi').2.2 Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.isCanonicalLevel_level (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W G.isAffine w).asIdeal
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart G.baseIdeal) G.componentIndex b₀ L0 parT hCL hinv Γ(Y.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal
      b₁.morphism.appTop.hom b₂.morphism.appTop.hom (hsm Y hY b₁) (hsm Y hY b₂) φ₁ φ₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.algebraMap_ground_mem_range Y) hφ₁ hφ₂
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.fractionMap_algebraMap_ground b₁ φ₁ hφ₁) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.fractionMap_algebraMap_ground b₂ φ₂ hφ₂) hkA hCan hpar h0c
  have hs0 : ∀ i < L0.length, (L0[i]!).depth = 0 := by
    intro i hi; rw [hlen] at hi; rw [hget i hi]; rfl
  have hsT := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.depth_level hpar hs0 (b₀ - 1)
  have hbT : b₀ - (b₀ - 1) ≤ 1 := by omega
  refine ⟨n + (b₀ - 1), _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount n b₀ mc L0, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators n b₀ gens L0, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.assembledParent n par parT, G.rank, G.componentIndex,
    fun i => ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 (b₀ - 1))[i]!).chart, (b₀ - 1) + 1, fun i l => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 (b₀ - 1))[i]!) l.val,
    fun i => ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 (b₀ - 1))[i]!).piCoefficient, fun i => ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 (b₀ - 1))[i]!).piExponent,
    fun i => ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L0 (b₀ - 1))[i]!).coordinateScales, ?_, ?_⟩
  · dsimp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartSkeletonAt]
    refine ⟨hpre.1, hpre.2.1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_lt mc L0 hn0]; exact hpre.2.2.2.1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt gens L0 hn0 0]; exact hpre.2.2.2.2.1
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.parent_lt_extended n b₀ mc gens par parT L0 hlen hpre.2.2.2.2.2.1 hpar
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.parent_surjective_extended n b₀ mc gens par parT L0 hlen hpre.2.2.2.2.2.2.1 hsurj
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_extended n b₀ mc gens par parT L0 _ _ _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart G.baseIdeal) G.componentIndex hCL hinv hchart hpfx hpre.2.2.2.2.2.2.2.1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt gens L0 hn0 0]; exact hpre.2.2.2.2.2.2.2.2.1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt gens L0 hn0 0]; exact hpre.2.2.2.2.2.2.2.2.2.1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.generators_of_lt gens L0 hn0 0]; exact hpre.2.2.2.2.2.2.2.2.2.2.1
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_of_le n b₀ mc L0 hlen 1 hn0]
      intro i hi
      rw [hpfx 1 hn0 i]
      exact hpre.2.2.2.2.2.2.2.2.2.2.2.1 i hi
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.exists_cosupport_exponent_extended n b₀ mc gens par parT L0 _ _ _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart G.baseIdeal) G.componentIndex hCL hinv hchart hpfx hCo
        hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.span_eq_extended n b₀ mc gens par parT L0 _ _ _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart G.baseIdeal) G.componentIndex hCL hinv hchart hpfx hkA hOv hov
        hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
      haveI := hYd
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.agreeNear_extended n b₀ mc gens par parT L0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W G.isAffine w).asIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart G.baseIdeal) G.componentIndex hCL hinv hchart hpfx hkA hCan
        Γ(Y.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal b₁.morphism.appTop.hom b₂.morphism.appTop.hom (hsm Y hY b₁) (hsm Y hY b₂) φ₁ φ₂
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.algebraMap_ground_mem_range Y) hφ₁ hφ₂ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.fractionMap_algebraMap_ground b₁ φ₁ hφ₁) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.fractionMap_algebraMap_ground b₂ φ₂ hφ₂)
        (hcanY Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂)
        (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂)
    · intro i hi; rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreLinks_congr (hchart _ i hi) (hinv _ i hi).2.2.2).1
    · intro i hi; rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreLinks_congr (hchart _ i hi) (hinv _ i hi).2.2.2).2.1
    · intro i hi; rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreLinks_congr (hchart _ i hi) (hinv _ i hi).2.2.2).2.2.1
    · intro i hi; rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreLinks_congr (hchart _ i hi) (hinv _ i hi).2.2.2).2.2.2
    · intro i hi i' hi'
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi hi'
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.overlapClause_of_nodeOverlap (hov _ i hi i' hi') (hsT i hi) (hsT i' hi') (hchart _ i hi) (hchart _ i' hi')
    · intro Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ i hi i' hi'
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi hi'
      haveI := hYd
      refine (hcanY Y hY hYd y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ (b₀ - 1) i hi i' hi').elim fun a ha => ⟨a, ha.1, ?_⟩
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.canonicalClause_of_nodeCanon Γ(Y.variety.X, ⊤) φ₁ φ₂ a ha.2 (hsT i hi) (hsT i' hi') (hchart _ i hi) (hchart _ i' hi')
  · intro i hi
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.levelCount_add] at hi
    refine ⟨?_, ?_⟩
    · rw [hchart _ i hi]; exact (hinv _ i hi).2.1
    · have hI := hCE k (FractionRing Γ(W.variety.X, ⊤)) G.rank _ _ _ _ _ _ _ hbT (hinv _ i hi).2.2.1
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.iteratedInversionInvariant_cast (by rw [hsT i hi]) (fun l => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet_eq _ l.val (by rw [hsT i hi]; exact l.2)) hI

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightDataFromGivenCharts
