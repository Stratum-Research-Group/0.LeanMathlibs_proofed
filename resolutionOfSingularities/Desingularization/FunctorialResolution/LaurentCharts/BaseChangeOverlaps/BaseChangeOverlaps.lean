import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.ChartSandwich
import Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.RatioSets
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.AdjoiningInverses
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfWeightZeroParts
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.BaseChangeOverlaps
universe u

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsDomain Γ(Y.variety.X, ⊤)] (a : Γ(Y.variety.X, ⊤)) : Set (FractionRing Γ(Y.variety.X, ⊤)) :=
  Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
    {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse {W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} [IsDomain Γ(W.variety.X, ⊤)] [IsDomain Γ(Y.variety.X, ⊤)] (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (a : Γ(Y.variety.X, ⊤)) (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) : Subalgebra k (FractionRing Γ(Y.variety.X, ⊤)) :=
  Algebra.adjoin k ((φ '' (O : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.normalization_baseChange (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)] [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)]
    (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (hφ : ∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (b.morphism.appTop.hom x)) (a : Γ(Y.variety.X, ⊤)) (ha : a ≠ 0)
    {r : ℕ} (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin r → FractionRing Γ(W.variety.X, ⊤))
    (hl : ∀ D, l D ≠ 0) (hlO : ∀ D, l D ∈ O) (hA : ∀ x : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x ∈ O)
    (hO : ∀ x : FractionRing Γ(W.variety.X, ⊤), IsIntegral O x → x ∈ O) (z : FractionRing Γ(Y.variety.X, ⊤))
    (hz : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ a O) z) : z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ a O := by
  have hspec := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_properties k (FractionRing Γ(W.variety.X, ⊤)) r O l hl hlO
  have hOic : IsIntegrallyClosedIn O (FractionRing Γ(W.variety.X, ⊤)) :=
    isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, hO x hx⟩, rfl⟩⟩
  have hzero : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) := by
    ext f
    constructor
    · intro hf
      have hf2 := (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.mp hf)
      have hf' := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.eq_single_coeff_zero_of_mem_degreeZeroSubalgebra (k := k) hf2.2
      refine ⟨f.coeff 0, (hspec.2.2 hOic _).mp ?_, hf'.symm⟩
      rw [← hf']
      exact hf2.1
    · rintro ⟨x, hx, rfl⟩
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.mpr ⟨(hspec.2.2 hOic x).mpr hx, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra x⟩
  have hbz := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.degreeZeroPart_baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) hspec.1 (O : Set (FractionRing Γ(W.variety.X, ⊤))) hzero
  have hgenA : ∀ x : Γ(W.variety.X, ⊤), AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l := fun x =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hA x, rfl⟩)))
  have hicl := _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart k s W Y b φ hφ a ha r (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) hgenA
  have hsub : ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ a O, AddMonoidAlgebra.single 0 y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) := by
    intro y hy
    refine _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.single_zero_mem_of_mem_adjoin_image φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (O : Set (FractionRing Γ(W.variety.X, ⊤))) _ (fun x hx => ?_) (fun b hb => ?_) hy
    · have h1 : AddMonoidAlgebra.single 0 x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l :=
        Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)))
      have h2 := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) h1
      rwa [AddMonoidAlgebra.mapRingHom_single] at h2
    · exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hzi : IsIntegral (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l)) (AddMonoidAlgebra.single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r) :=
    IsIntegral.map_of_comp_eq (R := _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ a O) (S := FractionRing Γ(Y.variety.X, ⊤))
      (T := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l)) (U := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)
      (RingHom.restrict (AddMonoidAlgebra.singleZeroRingHom : FractionRing Γ(Y.variety.X, ⊤) →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ a O) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l)) hsub)
      (AddMonoidAlgebra.singleZeroRingHom : FractionRing Γ(Y.variety.X, ⊤) →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)
      (by ext; rfl) hz
  have hmem : (AddMonoidAlgebra.single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) := by
    show _ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) ((integralClosure (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)).restrictScalars k)
    rw [hicl]
    exact hzi
  have h0 : (AddMonoidAlgebra.single 0 z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r)) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.mpr ⟨hmem, _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra z⟩
  rw [hbz] at h0
  obtain ⟨x, hx, hxz⟩ := h0
  have hxz' : x = z := by
    have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) r => f.coeff 0) hxz
    simpa using this
  rw [← hxz']
  exact hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.canonical_ideals_eq [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X}
    (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) :
    G.baseIdeal.map b₁.morphism.appTop.hom = G.baseIdeal.map b₂.morphism.appTop.hom ∧ G.chartIdeal.map b₁.morphism.appTop.hom = G.chartIdeal.map b₂.morphism.appTop.hom ∧
      (∀ D, (G.componentIdeal D).map b₁.morphism.appTop.hom = (G.componentIdeal D).map b₂.morphism.appTop.hom) ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b₁.morphism.appTop.hom = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b₂.morphism.appTop.hom := by
  have hcan := G.isGoodBase.2.2.2.2.2 Y hY b₁ b₂
  have hIS₁ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W Y G.isAffine hY b₁
  have hIS₂ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W Y G.isAffine hY b₂
  exact ⟨hcan.1, hcan.2.1, hcan.2.2, hIS₁.trans hIS₂.symm⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.overlap_side (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsAffine W.variety.X]
    [IsDomain Γ(W.variety.X, ⊤)] (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)] (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (h₁ : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
    (h₂ : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x))
    (hc : G.baseIdeal.map b₁.morphism.appTop.hom = G.baseIdeal.map b₂.morphism.appTop.hom ∧ G.chartIdeal.map b₁.morphism.appTop.hom = G.chartIdeal.map b₂.morphism.appTop.hom ∧
      (∀ D, (G.componentIdeal D).map b₁.morphism.appTop.hom = (G.componentIdeal D).map b₂.morphism.appTop.hom) ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b₁.morphism.appTop.hom = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b₂.morphism.appTop.hom)
    (a : Γ(Y.variety.X, ⊤)) (ha : a ≠ 0) (O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤)))
    (l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)) (hO : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) (hO' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O' l')
    (hA' : ∀ x : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x ∈ O') :
    (∃ c ci : FractionRing Γ(Y.variety.X, ⊤), c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a O' ∧ c * ci = 1 ∧
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a O' : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a O) =
        Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a O' : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {ci})) ∧
    ∀ D, φ₁ (l D) / φ₂ (l' D) ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a O : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a O') ∧
      φ₂ (l' D) / φ₁ (l D) ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a O : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a O') := by
  set X₁ := φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤)))
  set X₂ := φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤)))
  set T := Algebra.adjoin Γ(Y.variety.X, ⊤) (X₁ ∪ X₂ ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) with hT
  obtain ⟨e, he0, heI, -, heT', hOI, hcol⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.chart_sandwich_base R W G b₁.morphism.appTop.hom b₂.morphism.appTop.hom φ₁ φ₂ h₁ h₂ hc.1
    hc.2.1 hc.2.2.1 hc.2.2.2 O O' l l' hO hO' T
    (fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩)))
    (fun x hx => Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
  set O₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a O
  set O₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a O'
  have hAdm' := hO'
  obtain ⟨-, hl0', -, -, ⟨hO'n, -⟩, -, _, -, -, -, hl'O⟩ := hAdm'
  have hO₂n : ∀ z : (FractionRing Γ(Y.variety.X, ⊤)), IsIntegral O₂ z → z ∈ O₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.normalization_baseChange W Y b₂ φ₂ h₂ a ha O' l' hl0'
    (fun D => (hl'O D).1) hA' hO'n
  have hX₂O₂ : ∀ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) X₂, x ∈ O₂ := fun x hx =>
    Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_left) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.mem_adjoin_union_range_of_mem_adjoin X₂ hx)
  have heO₂ : e ∈ O₂ := hO₂n e (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_subset _ O₂ hX₂O₂ heI)
  have hee : e * e⁻¹ = 1 := mul_inv_cancel₀ he0
  set O₂e := Algebra.adjoin k ((O₂ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {e⁻¹})
  have hO₂en : ∀ z : (FractionRing Γ(Y.variety.X, ⊤)), IsIntegral O₂e z → z ∈ O₂e := fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_adjoin_of_isIntegral O₂ hO₂n heO₂ hee z hz
  have hS₂e : ∀ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((Algebra.adjoin Γ(Y.variety.X, ⊤) X₂ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {e⁻¹}), x ∈ O₂e := by
    intro x hx
    refine Algebra.adjoin_induction (hx := hx) (fun z hz => ?_) (fun b => ?_) (fun x y _ _ hx hy => O₂e.add_mem hx hy)
      (fun x y _ _ hx hy => O₂e.mul_mem hx hy)
    · rcases hz with hz | hz
      · exact Algebra.subset_adjoin (Or.inl (hX₂O₂ z hz))
      · exact Algebra.subset_adjoin (Or.inr hz)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr (Or.inl ⟨b, rfl⟩))))
  have hO₁le : O₁ ≤ O₂e := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact hO₂en _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_subset _ O₂e hS₂e (hOI x hx))
    · intro z hz
      exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr hz)))
  have hTle : ∀ x ∈ T, x ∈ Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₂) := by
    intro x hx
    have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.mem_adjoin_union_range_of_mem_adjoin (k := k) (X₁ ∪ X₂ ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) hx
    refine Algebra.adjoin_le ?_ h
    rintro z (((hz | hz) | hz) | hz)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hz)))
    · exact Algebra.subset_adjoin (Or.inr (Algebra.subset_adjoin (Or.inl hz)))
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr (Or.inr hz))))
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr (Or.inl hz))))
  have hUle : ∀ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) (X₁ ∪ X₂), x ∈ Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₂) :=
    fun x hx => hTle x (Algebra.adjoin_mono Set.subset_union_left hx)
  refine ⟨⟨e, e⁻¹, heO₂, hee, le_antisymm ?_ ?_⟩, fun D => ⟨hUle _ (hcol D).1, hUle _ (hcol D).2⟩⟩
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) ?_)
    intro z hz
    exact hO₁le hz
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) ?_)
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    have h := hTle _ heT'
    rw [show Algebra.adjoin k ((O₁ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₂) = Algebra.adjoin k ((O₂ : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ O₁) by
      rw [Set.union_comm]] at h
    exact h

end

end Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.BaseChangeOverlaps
