import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.CanonicalSpans
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.GeneratorListsOfIdeals
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.RadicalCuts
import Desingularization.FunctorialResolution.LaurentCharts.ChainsFromGoodSetups
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.CanonicalPairsUnderLocalization
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.OverlapsUnderLocalization
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairSkeletons
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularityAwayFromTorus
import Desingularization.FunctorialResolution.LaurentCharts.ColonIdealsAndNormality
import Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.DegreeZeroLocalization
import Desingularization.FunctorialResolution.LaurentCharts.EmptyColumnsAndZeroSets
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.CanonicalBodiesAndHomogeneousIdeals
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividingPowers
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedChartProperties
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.GoodnessAlongPipes
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapTheorems
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.LaurentCharts.UniformizerDivisibility.UniformizerDivisibility
import Desingularization.FunctorialResolution.LaurentIntegralClosure.CoordinateIdealBaseChange
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.ChartsFromFractionField
universe u

section

open AlgebraicGeometry AddMonoidAlgebra CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.isNoetherianRing_globalSections_of_isAffine (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) : IsNoetherianRing Γ(W.variety.X, ⊤) := by
  have := hW
  have h1 : RingHom.FiniteType (W.variety.s.appTop).hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp W.variety.lft
  let := (W.variety.s.appTop).hom.toAlgebra
  have : Algebra.FiniteType Γ(Spec (CommRingCat.of k), ⊤) Γ(W.variety.X, ⊤) := h1
  have : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) :=
    isNoetherianRing_of_ringEquiv k (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm
  exact Algebra.FiniteType.isNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) Γ(W.variety.X, ⊤)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.exists_generatorLists (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)
    [IsDomain Γ(W.variety.X, ⊤)] : ∃ (La Ls Lb Le : List Γ(W.variety.X, ⊤)) (N e : ℕ), _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.GeneratorListsSpan R W G La Ls Lb Le N e := by
  have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.isNoetherianRing_globalSections_of_isAffine W G.isAffine
  obtain ⟨-, -, -, -, hP, -⟩ := G.isGoodBase
  obtain ⟨-, -, -, -, -, -, -, ⟨a, haI, ha⟩, ⟨b, hbI, hb⟩, ⟨x, hxI, hx⟩, N, e, h1, h2⟩ := hP
  obtain ⟨La, hLa⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.exists_list_span_eq G.baseIdeal (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ne_bot_of_exists_nonZeroDivisor ⟨a, haI, ha⟩)
  obtain ⟨Ls, hLs⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.exists_list_span_eq _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ne_bot_of_exists_nonZeroDivisor ⟨x, hxI, hx⟩)
  obtain ⟨Lb, hLb⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.exists_list_span_eq G.chartIdeal (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ne_bot_of_exists_nonZeroDivisor ⟨b, hbI, hb⟩)
  obtain ⟨Le, hLe⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.exists_list_span_eq
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e)
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ne_bot_of_exists_nonZeroDivisor ⟨x ^ e, Ideal.pow_mem_pow hxI e, pow_mem hx e⟩)
  exact ⟨La, Ls, Lb, Le, N, e, hLa, hLs, hLb, hLe, h1, h2⟩

private theorem map_localization_atPrime_eq_top_of_not_le {A : Type u} [CommRing A] {Sj P : Ideal A} [P.IsPrime] (hP : ¬ Sj ≤ P) :
    Sj.map (algebraMap A (Localization.AtPrime P)) = ⊤ := by
  obtain ⟨x, hxS, hxP⟩ := SetLike.not_le_iff_exists.mp hP
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxS)
    (IsLocalization.map_units (Localization.AtPrime P) (⟨x, hxP⟩ : P.primeCompl))

private theorem firstChart_baseChange_eq {A : Type u} [CommRing A] [IsDomain A] {B : Type u} [CommRing B] (b₁ b₂ : A →+* B)
    (φ₁ φ₂ : FractionRing A →+* FractionRing B) {La Ls Lb Le : List A} {N : ℕ} (ha0 : ∀ x ∈ La, x ≠ 0)
    (hs0 : ∀ x ∈ Ls, x ≠ 0) {l l' : ℕ} (hl : l < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) (hl' : l' < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (hφ₁ : ∀ x, φ₁ (algebraMap A _ x) = algebraMap B _ (b₁ x)) (hφ₂ : ∀ x, φ₂ (algebraMap A _ x) = algebraMap B _ (b₂ x))
    (hJ : (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls}).map b₁ =
      (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls}).map b₂)
    (hb : (Ideal.span {x | x ∈ Lb}).map b₁ = (Ideal.span {x | x ∈ Lb}).map b₂)
    (he : (Ideal.span {x | x ∈ Le}).map b₁ = (Ideal.span {x | x ∈ Le}).map b₂)
    {C C' : Subalgebra A (FractionRing A)} {g g' : List (FractionRing A)} (hC : C = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l)
    (hC' : C' = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls l') (hg : g = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l) (hg' : g' = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N l') :
    Submodule.span (Algebra.adjoin B ((φ₁ '' (C : Set (FractionRing A))) ∪ φ₂ '' (C' : Set (FractionRing A))))
        (φ₁ '' {x | x ∈ g}) =
      Submodule.span (Algebra.adjoin B ((φ₁ '' (C : Set (FractionRing A))) ∪ φ₂ '' (C' : Set (FractionRing A))))
        (φ₂ '' {x | x ∈ g'}) := by
  subst hC hC' hg hg'
  apply le_antisymm
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_map_secondGenerators_le b₁ b₂ φ₁ φ₂ ha0 hs0 hl hl' hφ₁ hφ₂ hJ hb he _
      (fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩))
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_map_secondGenerators_le b₂ b₁ φ₂ φ₁ ha0 hs0 hl' hl hφ₂ hφ₁ hJ.symm hb.symm he.symm _
      (fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.firstTwoLevels_of_generatorLists {p : ℕ} [PerfectField k] [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
    {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    {La Ls Lb Le : List Γ(W.variety.X, ⊤)} {N e : ℕ} (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.GeneratorListsSpan R W G La Ls Lb Le N e)
    (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ) (mc : ℕ → ℕ)
    (h00 : gens 0 0 = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls) (hmc0 : mc 0 = 1) (hmc1 : mc 1 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (h1 : ∀ i < mc 1, par 0 i = (0, i) ∧ gens 1 i = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.IsFirstTwoLevelsSetup R W G.isAffine w G.baseIdeal gens par mc e := by
  have hW : IsAffine W.variety.X := G.isAffine
  obtain ⟨⟨La0, La0', hLa⟩, ⟨Ls0, Ls0', hLs⟩, ⟨Lb0, Lb0', hLb⟩, ⟨Le0, Le0', hLe⟩, -, hcl2⟩ := hL
  obtain ⟨hgen, -, hpushed, -, -, hmaps⟩ := G.isGoodBase
  have hpar : ∀ i < mc 1, (par 0 i).1 < mc 0 ∧ (par 0 i).2 < (gens 0 (par 0 i).1).length := by
    intro i hi
    rw [(h1 i hi).1, hmc0, h00, ← hmc1]
    exact ⟨Nat.one_pos, hi⟩
  obtain ⟨⟨g0ne, g0mem⟩, g0ι, hspan00, hprin1⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStep_chart_properties (gens := gens) (par := par)
    (mc := mc) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) hLa hLs La0' Ls0' La0 Ls0 h00 hmc0 hpar
  have hC1 : ∀ i < mc 1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par 1 i =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstStepChart La Ls i := by
    intro i hi
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.iteratedChart_one_eq h00 hmc0 (hpar i hi).1, (h1 i hi).1]
    rfl
  have hlen : ∀ i < mc 1, i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length := fun i hi => hmc1 ▸ hi
  have hSj : ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s),
      IsAffine Y.variety.X → ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W,
      Ideal.map (b.morphism.appTop).hom (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y :=
    fun Y hY b => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff
      k p s j R W Y hW hY b
  have hb0 : ∀ b ∈ Lb, b ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet
      (Ideal.span {x | x ∈ La} ^ N * Ideal.span {x | x ∈ Ls}) := by
    intro b hb
    rw [hLa, hLs]
    exact hcl2 (hLb ▸ Ideal.subset_span hb)
  refine ⟨hgen, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.isNormOfTower_of_pushed hpushed, hmc0, ?_, ?_, g0ι, ?_, ?_, hprin1, ?_, ?_, ?_⟩
  · intro Y hY b₁ b₂
    refine ⟨(hmaps Y hY b₁ b₂).1, ?_⟩
    show Ideal.map _ (Ideal.span {a | algebraMap _ _ a ∈ gens 0 0}) = Ideal.map _ (Ideal.span {a | algebraMap _ _ a ∈ gens 0 0})
    rw [hspan00, Ideal.map_mul, Ideal.map_mul, (hmaps Y hY b₁ b₂).1, hSj Y hY b₁, hSj Y hY b₂]
  · intro t ht i hi
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · obtain rfl : i = 0 := by omega
      exact ⟨g0ne, g0mem⟩
    · rw [(h1 i hi).2, hC1 i hi]
      exact ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators_ne_nil Le0, fun g hg =>
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators_mem_firstStepChart La0' Ls0' Lb0' Le0' hb0 (hlen i hi) g hg⟩
  · show Ideal.span {a | algebraMap _ _ a ∈ gens 0 0} ≤ _
    rw [hspan00]
    exact Ideal.mul_le_inf.trans inf_le_right
  · refine ⟨1, ?_, fun P _ hP => ?_⟩
    · show Ideal.span {a | algebraMap _ _ a ∈ gens 0 0} ≤ _
      rw [hspan00, pow_one]
      exact Ideal.mul_le_inf.trans inf_le_left
    · show _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet
        (Ideal.map _ (Ideal.span {a | algebraMap _ _ a ∈ gens 0 0})) = _
      rw [hspan00, pow_one, Ideal.map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.ChartsFromFractionField.map_localization_atPrime_eq_top_of_not_le hP,
        Ideal.mul_top]
  · intro i hi a ha
    rw [(h1 i hi).2, hC1 i hi]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.algebraMap_mem_span_secondGenerators _ hLe a ha
  · intro t ht i hi i' hi'
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · obtain rfl : i = 0 := by omega
      obtain rfl : i' = 0 := by omega
      rfl
    · rw [(h1 i hi).2, (h1 i' hi').2, hC1 i hi, hC1 i' hi']
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_secondGenerators_eq La0' Ls0' (hlen i hi) (hlen i' hi')
  · intro Y hY y hy b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ t ht i hi i' hi'
    have hJ : ∀ n : ℕ, Ideal.map (b₁.morphism.appTop).hom (G.baseIdeal ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) =
        Ideal.map (b₂.morphism.appTop).hom (G.baseIdeal ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) := by
      intro n
      rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, (hmaps Y hY b₁ b₂).1, hSj Y hY b₁, hSj Y hY b₂]
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · obtain rfl : i = 0 := by omega
      obtain rfl : i' = 0 := by omega
      apply _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.submodulesAgreeAtPrime_of_eq
      congr 1
      rw [h00]
      apply _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.span_map_firstGenerators_eq _ _ φ₁ φ₂ La Ls hφ₁ hφ₂
      rw [hLa, hLs]
      simpa using hJ 1
    · apply _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.submodulesAgreeAtPrime_of_eq
      congr 1
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.ChartsFromFractionField.firstChart_baseChange_eq _ _ φ₁ φ₂ La0' Ls0' (hlen i hi) (hlen i' hi') hφ₁ hφ₂
        ?_ ?_ ?_ (hC1 i hi) (hC1 i' hi') (h1 i hi).2 (h1 i' hi').2
      · rw [hLa, hLs]
        exact hJ N
      · rw [hLb]
        exact (hmaps Y hY b₁ b₂).2.1
      · rw [hLe, Ideal.map_pow, Ideal.map_pow, hSj Y hY b₁, hSj Y hY b₂]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_good [PerfectField k] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)
    [IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (hsnc : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.HasNormalCrossingsOnChainPieces (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C) (Cn : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank)
    (hc : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d) (hs : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.HasUniformizerDivisibility Cn d) (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.LaurentChartRegularOffUniformizer d) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart d.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) =
        (fun x => AddMonoidAlgebra.single 0 x) '' (Cn : Set (FractionRing Γ(W.variety.X, ⊤))) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLaurentChartInvariant d.chart d.uniformizerCoeff d.uniformizerDegree d.inverseBoundaryEquation ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C d.chart d.inverseBoundaryEquation ∧
      (∃ hπ : AddMonoidAlgebra.single d.uniformizerDegree d.uniformizerCoeff ∈ d.chart, Ideal.span {(⟨_, hπ⟩ : d.chart)} =
        (Ideal.span {x : d.chart | ∃ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) =
          AddMonoidAlgebra.single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a)}).radical) ∧
      (∀ (Q : Ideal d.chart) [Q.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal d.chart Q →
        ∀ hπ : AddMonoidAlgebra.single d.uniformizerDegree d.uniformizerCoeff ∈ d.chart, (⟨_, hπ⟩ : d.chart) ∉ Q →
          IsRegularLocalRing (Localization.AtPrime Q)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -, -, h18, h19, ⟨hπ, hspan⟩, -, -, -, -,
    t, ht, -, -, -, -, hl0, hl, -⟩ := hc
  obtain ⟨hsq, hdp1, hdp2, -, hdp4, -, -⟩ := hs
  obtain ⟨hπY, hreg⟩ := hy
  have hself : ∀ (c : FractionRing Γ(W.variety.X, ⊤)) (n : Fin G.rank → ℤ),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower d.blowupChart c n c n :=
    fun c n => ⟨1, 1, one_mem _, by rw [pow_one, mul_one]⟩
  have hLB : ∀ x, x ∈ d.laurentChart → x ∈ d.blowupChart := fun x hx =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_le_iteratedNormalizedBlowupChart _ _ _ _ _ _ _ _ hx
  have hBC : ∀ x, x ∈ d.blowupChart → x ∈ d.chart := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAL : ∀ x, x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart d.baseAlgebra d.boundaryEquation → x ∈ d.laurentChart := fun x hx =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.adjoinLaurentChart_subset_normalizedLaurentChart _ _ hx
  have hregB := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_regular_awayFromMonomial d.baseAlgebra
    d.boundaryEquation d.firstGenerators d.firstCoeff d.firstDegree d.secondGenerators d.secondCoeff d.secondDegree
    d.baseUniformizerCoeff d.baseUniformizerDegree d.baseUniformizerCoeff d.baseUniformizerDegree h19 h19 hπY h10
    (h12 h11) h12 h13 (h15 h14) h15 (hself _ _) (hself _ _) hdp1 hdp2 hreg
  have hπB : single d.baseUniformizerDegree d.baseUniformizerCoeff ∈ d.blowupChart := hLB _ hπY
  have hregC := _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.isRegularLocalRing_localization (W := d.blowupChart) hl0 hl hπB hdp4
    (fun P hPp hP hn => @hregB P hPp hP hπB hn)
  have hgr := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.piInverted_graded
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_isGradedSubalgebra _ _ _ _ _ _ _ _ h4 h5) hl0 hl
  have hft := _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.finiteType_and_noetherian_localization
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_finiteType d.baseAlgebra d.boundaryEquation h8 h9 _ h6 d.firstCoeff
      d.firstDegree _ h7 d.secondCoeff d.secondDegree).1 d.localizingElement
  have hparB := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_awayFromMonomial_eq_and_root d.baseAlgebra
    d.boundaryEquation h3 d.firstGenerators d.firstCoeff d.firstDegree d.secondGenerators d.secondCoeff d.secondDegree
    d.baseUniformizerCoeff d.baseUniformizerDegree d.baseUniformizerCoeff d.baseUniformizerDegree h19 h19 hπY hsq h10
    (h12 h11) h12 h13 (h15 h14) h15 (hself _ _) (hself _ _) hdp1 hdp2
  have hpar := _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.rootOffZ_localization hl0 hl h18 h19 hdp4 hparB
  have hτ : ∀ D, d.inverseBoundaryEquation D ≠ 0 := fun D => inv_ne_zero (h3 D)
  refine ⟨h1, ⟨hgr, hft.2, hft.1, h18, hπ, ?_, fun D => ⟨hτ D, ?_, ?_, ?_⟩, hpar⟩, h2, ⟨hπ, hspan⟩, hregC⟩
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.goodGradedPi_of_linked_regular_chart _ _ _ _ C d.chart d.inverseBoundaryEquation _ hπ hgr
      hft.2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isHomEl_single _ _) hτ hsnc h2 hspan
      (fun Q hQp hQ hn => @hregC Q hQp hQ hπ hn)
  · exact hBC _ (hLB _ (hAL _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))))
  · have : (single (-(2 • Pi.single D 1)) (d.inverseBoundaryEquation D)⁻¹ :
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (d.boundaryEquation D) := by
      simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum.inverseBoundaryEquation]
    rw [this]
    exact hBC _ (hLB _ (hAL _ (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))))
  · exact hBC _ (hLB _ (hAL _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩))))))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.uniformizerRadical_of_span_eq_radical {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra A K] {r : ℕ}
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Sj : Ideal A) (cπ : K) (nπ : Fin r → ℤ) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hA : ∀ a : A, (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hrad : Ideal.span {(⟨_, hπ⟩ : R)} =
      (Ideal.span {x : R | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (algebraMap A K a)}).radical) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical R Sj cπ nπ := by
  have key : ∀ z ∈ Ideal.span {x : R | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (algebraMap A K a)},
      (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈
        Submodule.span R ((fun s => (single 0 (algebraMap A K s) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (Sj : Set A)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, hxa⟩ := hx
      exact Submodule.subset_span ⟨a, ha, hxa.symm⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have h := Submodule.smul_mem _ c hx
      simp only [Subalgebra.smul_def, smul_eq_mul] at h
      simpa using h
  refine ⟨fun t ht => ?_, ?_⟩
  · have hmem : (⟨_, hA t⟩ : R) ∈ Ideal.span {(⟨_, hπ⟩ : R)} := by
      rw [hrad]
      exact Ideal.le_radical (Ideal.subset_span ⟨t, ht, rfl⟩)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    refine ⟨1, c, c.2, ?_⟩
    rw [pow_one, mul_comm]
    exact (congrArg Subtype.val hc).symm
  · have hmem : (⟨_, hπ⟩ : R) ∈ (Ideal.span {x : R | ∃ a ∈ Sj, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (algebraMap A K a)}).radical := by
      rw [← hrad]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨N, hN⟩ := hmem
    exact ⟨N, by simpa using key _ hN⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.single_zero_algebraMap_mem {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra A K] {r : ℕ}
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Cn : Subalgebra A K)
    (hz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (Cn : Set K)) (a : A) :
    (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
  have hx : (single 0 (algebraMap A K a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set _) := by
    rw [hz]
    exact ⟨_, Cn.algebraMap_mem a, rfl⟩
  exact (Algebra.mem_inf.mp hx).1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_principal_generators (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (Cn : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank) (hc : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d) :
    (∃ f ∈ G.chartIdeal, algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) f ≠ 0 ∧ ∀ g ∈ G.chartIdeal,
      algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) g *
        (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) f)⁻¹ ∈ Cn) ∧
    ∃ (t : FractionRing Γ(W.variety.X, ⊤)) (ht : t ∈ Cn), t ≠ 0 ∧
      Submodule.span Cn (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) '' (G.baseIdeal : Set Γ(W.variety.X, ⊤))) =
        Submodule.span Cn {t} ∧
      ∀ D, ∃ hℓ : (d.inverseBoundaryEquation D)⁻¹ ∈ Cn,
        (G.componentIdeal D).map (algebraMap Γ(W.variety.X, ⊤) Cn) = Ideal.span {(⟨t, ht⟩ : Cn) ^ G.degree * ⟨_, hℓ⟩} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h24, t, ht, ht0, hspan, hD, -⟩ := hc
  exact ⟨h24, t, ht, ht0, hspan, hD⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_generators_ne_zero (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (Cn : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank) (hc : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d) :
    (∀ D, d.boundaryEquation D ≠ 0) ∧ d.firstCoeff ≠ 0 ∧ (single d.firstDegree d.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ d.firstGenerators ∧
      d.secondCoeff ≠ 0 ∧ (single d.secondDegree d.secondCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ d.secondGenerators ∧ d.uniformizerCoeff ≠ 0 := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, h10, h11, -, h13, h14, -, -, -, h18, -⟩ := hc
  exact ⟨h3, h10, h11, h13, h14, h18⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_degreeZero_eq_and_isGraded (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (Cn : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank) (hc : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart d.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) =
        (fun x => AddMonoidAlgebra.single 0 x) '' (Cn : Set (FractionRing Γ(W.variety.X, ⊤))) ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra d.chart ∧ (single d.uniformizerDegree d.uniformizerCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ d.chart ∧
      (∀ x : Γ(W.variety.X, ⊤), algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) x ∈ d.baseAlgebra) ∧
      d.localizingElement ≠ 0 ∧ (single 0 d.localizingElement : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ d.blowupChart := by
  obtain ⟨h1, -, -, h4, h5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hπ, -⟩, -, -, -, -, t, ht, -, -, -, hx, hl0, hl, -⟩ := hc
  refine ⟨h1, ?_, hπ, hx, hl0, hl⟩
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.piInverted_graded
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_isGradedSubalgebra
      _ _ _ _ _ _ _ _ h4 h5) hl0 hl

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.chainChartConditions_of_constructedCharts [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
    {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    {La Ls Lb Le : List Γ(W.variety.X, ⊤)} {N e : ℕ} (hSet : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e)
    (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (dat : ℕ → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank)
    (hB : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainConstruction R W G C La Ls Lb Le N mc gens par dat)
    (hcs : ∀ i < mc 5, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.HasUniformizerDivisibility (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par 5 i) (dat i))
    (hy : ∀ i < mc 5, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.LaurentChartRegularOffUniformizer (dat i)) (hps : ∀ i < mc 5, ∀ i' < mc 5, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairUniformizersAssociated (dat i) (dat i'))
    (hbc : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePart R W w mc gens par G.rank (fun i => (dat i).chart) (fun i => (dat i).uniformizerCoeff) (fun i => (dat i).uniformizerDegree)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartSkeletonAt R W G.isAffine w G.baseIdeal (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W) 5 mc gens par G.rank G.componentIndex (fun i => (dat i).chart) 1
      (fun i _ => {AddMonoidAlgebra.single ((dat i).uniformizerDegree) ((dat i).uniformizerCoeff)}) (fun i => (dat i).uniformizerCoeff) (fun i => (dat i).uniformizerDegree)
      (fun i => (dat i).inverseBoundaryEquation) := by
  have hW : IsAffine W.variety.X := G.isAffine
  obtain ⟨hreg, hprinc, hcan, hhom, hsnc, hL⟩ := hSet
  obtain ⟨h00, hmc0, hmc1, h1, hCh, hcc, hpc, hbcp⟩ := hB
  obtain ⟨f1, f2, -, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.firstTwoLevels_of_generatorLists (p := p) R W G hL gens par mc h00 hmc0 hmc1 h1
  obtain ⟨c1, c2, c3, ⟨e', c4⟩, c5, c6⟩ := hCh
  obtain ⟨-, -, hpushed, hempty, hgpb, -⟩ := G.isGoodBase
  obtain ⟨-, -, -, -, hPS, hPI, -⟩ := hgpb
  have hgood : ∀ i < mc 5, _ := fun i hi =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_good R W G C hsnc _ (dat i) (hcc i hi) (hcs i hi) (hy i hi)
  have hprg : ∀ i < mc 5, _ := fun i hi =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_principal_generators R W G C _ (dat i) (hcc i hi)
  have hnz : ∀ i < mc 5, _ := fun i hi =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_generators_ne_zero R W G C _ (dat i) (hcc i hi)
  have hdz : ∀ i < mc 5, _ := fun i hi =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_degreeZero_eq_and_isGraded R W G C _ (dat i) (hcc i hi)
  have hcut : ∀ i < mc 5, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiCutsBoundary
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par 5 i) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)
      (dat i).uniformizerCoeff (dat i).uniformizerDegree (dat i).inverseBoundaryEquation := by
    intro i hi
    obtain ⟨hz, ⟨hgr, -, -, -, hπ, -, hτ, -⟩, -, ⟨hπ', hrad⟩, -⟩ := hgood i hi
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.boundary_cut_by_pi _ _ _ _ _ _ _ _ _ _ hgr
      (fun D => ⟨(hτ D).1, (hτ D).2.1, (hτ D).2.2.1⟩) hπ hz
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.uniformizerRadical_of_span_eq_radical _ _ _ _ hπ' (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.single_zero_algebraMap_mem _ _ hz) hrad)
  refine ⟨f1, f2, by norm_num, hmc0, f4, c1, c2, ?_, f6, f7, f8, f9, ?_, ?_, ?_, hcut, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 8
  · intro Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ i hi i' hi'
    have : IsAffine Y.variety.X := hY
    obtain ⟨a, ha, c, m, hc0, r1, r2, r3, r4, r5, r6⟩ :=
      hbc Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ i hi i' hi'
    have ha0 : a ≠ 0 := fun h => ha (h ▸ Ideal.zero_mem _)
    have hk : ∀ c : k, ∃ z, (algebraMap k (FractionRing Γ(Y.variety.X, ⊤))) c =
        (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) z := fun c => ⟨_, rfl⟩
    have hfl₁ : (b₁.morphism.appTop).hom.Flat :=
      ((HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp b₁.smooth).flat
    have hfl₂ : (b₂.morphism.appTop).hom.Flat :=
      ((HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp b₂.smooth).flat
    refine ⟨a, ha, c, m, hc0, r1, r2, r3, r4, r5, r6, ?_, ?_⟩
    · exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_flat_baseChange_laurentChart hk _
        hfl₁ φ₁ hφ₁ a ha0 G.rank (dat i).chart (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.single_zero_algebraMap_mem _ _ (hdz i hi).1)
    · exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.exists_flat_baseChange_laurentChart hk _
        hfl₂ φ₂ hφ₂ a ha0 G.rank (dat i').chart (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.single_zero_algebraMap_mem _ _ (hdz i' hi').1)
  · intro t ht i hi
    rcases Nat.lt_or_ge t 2 with h | h
    · exact f5 t h i hi
    · exact c3 t h ht i hi
  · refine ⟨max e e', fun t ht ht0 i hi a ha => ?_⟩
    rcases Nat.lt_or_ge t 2 with h | h
    · obtain rfl : t = 1 := by omega
      exact f10 i hi a (Ideal.pow_le_pow_right (le_max_left _ _) ha)
    · exact c4 t h ht i hi a (Ideal.pow_le_pow_right (le_max_right _ _) ha)
  · intro t ht i hi i' hi'
    rcases Nat.lt_or_ge t 2 with h | h
    · exact f11 t h i hi i' hi'
    · exact c5 t h ht i hi i' hi'
  · intro Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ t ht i hi i' hi'
    rcases Nat.lt_or_ge t 2 with h | h
    · exact f12 Y hY y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ t h i hi i' hi'
    · exact c6 Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ t h ht i hi i' hi'
  · intro i hi D Q hQ hnot
    obtain ⟨hz, ⟨hgr, -, -, hc0, hπ, -, hτ, -⟩, -, -, -⟩ := hgood i hi
    obtain ⟨-, t, ht, ht0, hspan, hD⟩ := hprg i hi
    obtain ⟨-, -, -, -, -, hIC, -⟩ := hcs i hi
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.columnIdeals_cut_by_coordinates_at_point k s j R W hW G.baseIdeal G.componentIndex G.degree
      G.componentIdeal hpushed _ hIC t ht ht0 hspan (dat i).chart _ _ _ hgr hz hc0 hπ (fun D => (hτ D).2.2.2)
      (fun D => ⟨(hτ D).1, (hτ D).2.1, (hτ D).2.2.1⟩) (hcut i hi) hD D Q hnot
  · intro i hi m hm Q hQ _
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.columnIdeal_not_le_of_empty k s j R W m (hempty m hm) _ Q
  · intro i hi Q hQ hle
    obtain ⟨hf, t, ht, ht0, hspan, -⟩ := hprg i hi
    obtain ⟨-, -, -, -, -, -, hICS⟩ := hcs i hi
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.boundary_principal_and_column_at_point k s j R W hW w G.baseIdeal G.chartIdeal G.componentIndex hPS hPI
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.isNormOfTower_of_pushed hpushed) hempty _ hICS hf ⟨t, ht, ht0, hspan⟩ Q hle
  · intro i hi i' hi'
    obtain ⟨hz, hgr, hπ, hx, hl0, hl⟩ := hdz i hi
    obtain ⟨hz', hgr', hπ', hx', hl0', hl'⟩ := hdz i' hi'
    obtain ⟨hb0, hf0, hfm, hs0, hsm, hu0⟩ := hnz i hi
    obtain ⟨hb0', hf0', hfm', hs0', hsm', hu0'⟩ := hnz i' hi'
    obtain ⟨⟨c, ci, c', ci', q1, q2, q3, q4, q5, q6⟩, hlq, hGn, hGJ⟩ := hpc i hi i' hi'
    obtain ⟨ov1, ov2, ev1, ev2⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.iteratedNormalizedBlowupChart_overlap k _ G.rank _ _ _ _
      hb0 hb0' c ci c' ci' q1 q2 q3 q4 q5 q6 hlq _ _ _ _ _ _ hf0 hf0' hfm hfm' hGn _ _ _ _ _ _ hs0 hs0' hsm hsm' hGJ
    obtain ⟨lv1, lv2, -, -⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.localized_overlaps_and_even_units k _ G.rank _ _ _ _
      hl0 hl0' hl hl' ov1 ov2 ev1 ev2
    obtain ⟨v, v', hv, hv', he, he'⟩ := hps i hi i' hi'
    obtain ⟨x1, x2, x3, x4⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.compatibleOverlap_of_degreeZeroOverlap k _ Γ(W.variety.X, ⊤)
      G.rank (fun x => ⟨_, rfl⟩) _ _ lv1 lv2 _ _ hz hz' _ _ _ _ hu0 hu0' hπ hπ' v v' hv hv' he he'
    exact ⟨x1, x2, fun _ => x3, x4⟩

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.baseChangePart_of_canonicalPairs (hCP : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.CanonicalPairsLocalize.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePartOfConstruction.{u} := by
  intro k _ _ p _ _ s j R W w G C La Ls Lb Le N e hSet mc gens par dat hB
  have : IsAffine W.variety.X := G.isAffine
  have : IsDomain Γ(W.variety.X, ⊤) := G.isDomain
  intro Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ i hi i' hi'
  obtain ⟨a, ha, hpc⟩ := hB.2.2.2.2.2.2.2 Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ i hi i' hi'
  have ha0 : a ≠ 0 := fun h => ha (h ▸ Ideal.zero_mem _)
  have hc := hB.2.2.2.2.2.1 i hi
  have hc' := hB.2.2.2.2.2.1 i' hi'
  obtain ⟨hz, hgr, hπ, hx, hl0, hl⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_degreeZero_eq_and_isGraded R W G C _ _ hc
  obtain ⟨hz', hgr', hπ', hx', hl0', hl'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_degreeZero_eq_and_isGraded R W G C _ _ hc'
  obtain ⟨hb0, hf0, hfm, hs0, hsm, hu0⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_generators_ne_zero R W G C _ _ hc
  obtain ⟨hb0', hf0', hfm', hs0', hsm', hu0'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_generators_ne_zero R W G C _ _ hc'
  obtain ⟨⟨c₀, ci₀, c₀', ci₀', h₁, h₂, h₃, h₄, h₅, h₆⟩, hlq, hGn, hGJ, huv⟩ := hpc
  have hsm₁ : (b₁.morphism.appTop).hom.Smooth :=
    (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp b₁.smooth
  have hsm₂ : (b₂.morphism.appTop).hom.Smooth :=
    (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp b₂.smooth
  have hk : ∀ c : k, ∃ z, (algebraMap k (FractionRing Γ(Y.variety.X, ⊤))) c =
      (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) z := fun c => ⟨_, rfl⟩
  have hA : ∀ x : Γ(W.variety.X, ⊤), (single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) x) :
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ (dat i).chart :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.single_zero_algebraMap_mem _ _ hz
  have hA' : ∀ x : Γ(W.variety.X, ⊤), (single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) x) :
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ (dat i').chart :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.single_zero_algebraMap_mem _ _ hz'
  have hdv := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coordinateIdeal_baseChange_le_of_smooth hk
    _ hsm₁ φ₁ hφ₁ a ha0 G.rank (dat i).chart hA
  have hdv' := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.coordinateIdeal_baseChange_le_of_smooth hk
    _ hsm₂ φ₂ hφ₂ a ha0 G.rank (dat i').chart hA'
  obtain ⟨c, m, hc0, hm, hadj, hex, hdeg, hzG, hD, -, -⟩ := hCP k s W Y b₁ b₂ φ₁ φ₂ hφ₁ hφ₂ a ha0 G.rank
    (dat i).chart (dat i').chart _ _ 1
    (fun _ => {single (dat i).uniformizerDegree (dat i).uniformizerCoeff})
    (fun _ => {single (dat i').uniformizerDegree (dat i').uniformizerCoeff})
    (dat i).uniformizerCoeff (dat i').uniformizerCoeff (dat i).uniformizerDegree (dat i').uniformizerDegree
    (dat i).baseAlgebra (dat i').baseAlgebra (dat i).boundaryEquation (dat i').boundaryEquation
    (dat i).firstGenerators (dat i').firstGenerators (dat i).firstCoeff (dat i').firstCoeff
    (dat i).firstDegree (dat i').firstDegree (dat i).secondGenerators (dat i').secondGenerators
    (dat i).secondCoeff (dat i').secondCoeff (dat i).secondDegree (dat i').secondDegree
    (dat i).localizingElement (dat i').localizingElement rfl rfl hl0 hl0' hl hl' hx hx' hb0 hb0' hf0 hf0' hfm hfm'
    hs0 hs0' hsm hsm' hgr hgr' hz hz' hu0 hu0' hπ hπ' (fun _ => rfl) (fun _ => rfl)
    c₀ ci₀ c₀' ci₀' h₁ h₂ h₃ h₄ h₅ h₆ hlq hGn hGJ huv (fun D => hdv D _ _) (fun D => hdv' D _ _)
  exact ⟨a, ha, c, m, hc0, hm, hadj, hex, hdeg, hzG, hD⟩

end

section

open AlgebraicGeometry

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.chartsFromFractionField_colorIdeal_of_chainConstruction_of_canonicalPairs (hCh : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainConstructionExists.{u}) (hCP : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.CanonicalPairsLocalize.{u}) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData.{u} _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal := by
  intro k _ _ p _ _ s j R W w G C hreg hprinc hcan hhom hsnc
  have : IsDomain Γ(W.variety.X, ⊤) := G.isDomain
  obtain ⟨La, Ls, Lb, Le, N, e, hL⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.exists_generatorLists R W G
  have hSet : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainSetting R W G C La Ls Lb Le N e := ⟨hreg, hprinc, hcan, hhom, hsnc, hL⟩
  obtain ⟨mc, gens, par, dat, hB⟩ := hCh k p s j R W w G C La Ls Lb Le N e hSet
  have hcs := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.uniformizer_divisibility_of_construction k p s j R W w G C La Ls Lb Le N e hSet
    mc gens par dat hB
  have hy := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.constructed_charts_regular_off_pi k p s j R W w G C La Ls Lb Le N e hSet
    mc gens par dat hB
  have hps := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.constructed_charts_pairwise_compatible k p s j R W w G C La Ls Lb Le N e hSet
    mc gens par dat hB
  have hbc := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.baseChangePart_of_canonicalPairs hCP k p s j R W w G C La Ls Lb Le N e hSet
    mc gens par dat hB
  refine ⟨5, mc, gens, par, fun i => (dat i).chart, fun i => (dat i).uniformizerCoeff,
    fun i => (dat i).uniformizerDegree, fun i => (dat i).inverseBoundaryEquation,
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.chainChartConditions_of_constructedCharts p R W G C hSet mc gens par dat hB hcs hy hps hbc, ?_⟩
  intro i hi
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.constructedChart_good R W G C hsnc _ (dat i) (hB.2.2.2.2.2.1 i hi) (hcs i hi) (hy i hi)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.chartsFromFractionField_colorIdeal_of_chainConstruction (hCh : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainConstructionExists.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData.{u} _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal := by
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.chartsFromFractionField_colorIdeal_of_chainConstruction_of_canonicalPairs hCh
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.canonical_chartPair_localization

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.chartsFromFractionField_colorIdeal : _root_.Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData.{u} _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal := by
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.chartsFromFractionField_colorIdeal_of_chainConstruction
    _root_.Desingularization.FunctorialResolution.LaurentCharts.chain_of_good_setup

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartAssembly.ChartsFromFractionField
