import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.IntegralUnitSandwich
import Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.RatioSetFamilies
import Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.RatioSets
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.ChartSandwich
universe u

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.chart_sandwich_base (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    {B L : Type u} [CommRing B] [Field L] [Algebra B L] (b₁ b₂ : Γ(W.variety.X, ⊤) →+* B)
    (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* L)
    (h₁ : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap B L (b₁ x))
    (h₂ : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap B L (b₂ x))
    (h𝔞 : G.baseIdeal.map b₁ = G.baseIdeal.map b₂) (h𝔟 : G.chartIdeal.map b₁ = G.chartIdeal.map b₂) (h𝔡 : ∀ D, (G.componentIdeal D).map b₁ = (G.componentIdeal D).map b₂)
    (hS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b₁ = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b₂)
    (O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (hO : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) (hO' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O' l') (T : Subalgebra B L) (hT₁ : ∀ x ∈ O, φ₁ x ∈ T)
    (hT₂ : ∀ x ∈ O', φ₂ x ∈ T) :
    ∃ e : L, e ≠ 0 ∧ IsIntegral (Algebra.adjoin B (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))))) e ∧ e ∈ T ∧
      e⁻¹ ∈ T ∧
      (∀ x ∈ O, IsIntegral (Algebra.adjoin B
        ((Algebra.adjoin B (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤)))) : Set L) ∪ {e⁻¹})) (φ₁ x)) ∧
      ∀ D, φ₁ (l D) / φ₂ (l' D) ∈ Algebra.adjoin B (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
          φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤)))) ∧
        φ₂ (l' D) / φ₁ (l D) ∈ Algebra.adjoin B (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
          φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤)))) := by
  classical
  obtain ⟨⟨c, s₁, α, δ, Of, φ, hc0, hs0, hα0, hδ0, hc, hs, hα, hδ, hRS, hInt, hφ, hφ0, hOeq, hl⟩, -⟩ := hO
  obtain ⟨⟨c', s₁', α', δ', Of', φ', hc0', hs0', hα0', hδ0', hc', hs', hα', hδ', hRS', -, -, -, hOeq', hl'⟩, -⟩ := hO'
  have hinj : ∀ {x : Γ(W.variety.X, ⊤)}, x ≠ 0 → algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) x ≠ 0 :=
    fun {x} hx h => hx (IsFractionRing.injective Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) (h.trans (map_zero _).symm))
  have hJ : ∀ i, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.idealFamily (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (G.baseIdeal ^ G.degree) G.componentIdeal i).map b₁ =
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.idealFamily (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (G.baseIdeal ^ G.degree) G.componentIdeal i).map b₂ := by
    rintro ((_ | _) | ⟨D, (_ | _)⟩)
    · exact hS
    · show (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1).map b₁ = (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1).map b₂
      rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, Ideal.map_pow, Ideal.map_pow, h𝔟, hS]
    · exact h𝔡 D
    · show (G.baseIdeal ^ G.degree).map b₁ = (G.baseIdeal ^ G.degree).map b₂
      rw [Ideal.map_pow, Ideal.map_pow, h𝔞]
  have hg : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.generatorFamily c s₁ α δ i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.idealFamily (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (G.baseIdeal ^ G.degree) G.componentIdeal i := by
    rintro ((_ | _) | ⟨D, (_ | _)⟩)
    exacts [hs, hc, hδ D, hα]
  have hg' : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.generatorFamily c' s₁' α' δ' i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.idealFamily (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (G.baseIdeal ^ G.degree) G.componentIdeal i := by
    rintro ((_ | _) | ⟨D, (_ | _)⟩)
    exacts [hs', hc', hδ' D, hα']
  have hg0 : ∀ i, algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.generatorFamily c s₁ α δ i) ≠ 0 := by
    rintro ((_ | _) | ⟨D, (_ | _)⟩)
    exacts [hinj hs0, hinj hc0, hinj (hδ0 D), hinj hα0]
  have hg0' : ∀ i, algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.generatorFamily c' s₁' α' δ' i) ≠ 0 := by
    rintro ((_ | _) | ⟨D, (_ | _)⟩)
    exacts [hinj hs0', hinj hc0', hinj (hδ0' D), hinj hα0']
  have hOfO : ∀ x ∈ Of, x ∈ O := fun x hx => by rw [hOeq]; exact Algebra.subset_adjoin (Or.inl hx)
  have hOfO' : ∀ x ∈ Of', x ∈ O' := fun x hx => by rw [hOeq']; exact Algebra.subset_adjoin (Or.inl hx)
  have hk : ∀ x : k, ∃ a : Γ(W.variety.X, ⊤), algebraMap k (FractionRing Γ(W.variety.X, ⊤)) x =
      algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a := fun x => ⟨_, rfl⟩
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.exists_integral_unit_sandwich b₁ b₂ φ₁ φ₂ h₁ h₂ hk _ hJ _ _ hg hg' hg0 hg0'
    _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSet_subset_ratioSetFamily _ _ _ _ _ _ _ _ _ hc (hinj hc0)) Of O O'
    (fun z hz => hOfO z (hRS (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily_subset _ _ _ _ _ _ _ _ _ hz)))
    (fun z hz => hOfO' z (hRS' (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily_subset _ _ _ _ _ _ _ _ _ hz))) hOfO hInt φ hφ hφ0 hOeq l l'
    (fun D => .inr (D, false)) (fun D => .inr (D, true)) hl hl' T hT₁ hT₂

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.mem_adjoin_of_integral_unit {B L : Type u} [CommRing B] [Field L] [Algebra B L] (k : Type u) [Field k] [Algebra k L]
    (X₁ X₂ : Set L) (e : L) (he0 : e ≠ 0) (heI : IsIntegral (Algebra.adjoin B X₂) e)
    (heT : e ∈ Algebra.adjoin B (X₁ ∪ X₂)) (heT' : e⁻¹ ∈ Algebra.adjoin B (X₁ ∪ X₂))
    (hOI : ∀ x ∈ X₁, IsIntegral (Algebra.adjoin B ((Algebra.adjoin B X₂ : Set L) ∪ {e⁻¹})) x)
    (hOI' : ∀ x ∈ X₁, IsIntegral (Algebra.adjoin B ((Algebra.adjoin B X₂ : Set L) ∪ {e⁻¹})) x)
    {ι : Type*} {f g : ι → L} (hf : ∀ D, f D ∈ Algebra.adjoin B (X₁ ∪ X₂))
    (hg : ∀ D, g D ∈ Algebra.adjoin B (X₁ ∪ X₂)) :
    e ≠ 0 ∧ IsIntegral (Algebra.adjoin k (X₂ ∪ Set.range (algebraMap B L))) e ∧
      e ∈ Algebra.adjoin k (X₁ ∪ X₂ ∪ Set.range (algebraMap B L)) ∧
      e⁻¹ ∈ Algebra.adjoin k (X₁ ∪ X₂ ∪ Set.range (algebraMap B L)) ∧
      (∀ x ∈ X₁, IsIntegral (Algebra.adjoin k ((Algebra.adjoin k (X₂ ∪ Set.range (algebraMap B L)) : Set L) ∪
        {e⁻¹})) x) ∧
      ∀ D, f D ∈ Algebra.adjoin k (X₁ ∪ X₂ ∪ Set.range (algebraMap B L)) ∧
        g D ∈ Algebra.adjoin k (X₁ ∪ X₂ ∪ Set.range (algebraMap B L)) ∧
        IsIntegral (Algebra.adjoin k ((Algebra.adjoin k (X₂ ∪ Set.range (algebraMap B L)) : Set L) ∪ {e⁻¹})) (f D) ∧
        IsIntegral (Algebra.adjoin k ((Algebra.adjoin k (X₂ ∪ Set.range (algebraMap B L)) : Set L) ∪ {e⁻¹})) (g D) := by
  set O₂ := Algebra.adjoin k (X₂ ∪ Set.range (algebraMap B L))
  set O₂e := Algebra.adjoin k ((O₂ : Set L) ∪ {e⁻¹})
  set S₂e := Algebra.adjoin B ((Algebra.adjoin B X₂ : Set L) ∪ {e⁻¹})
  have hTle : ∀ x ∈ Algebra.adjoin B (X₁ ∪ X₂), x ∈ Algebra.adjoin k (X₁ ∪ X₂ ∪ Set.range (algebraMap B L)) :=
    fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.mem_adjoin_union_range_of_mem_adjoin (X₁ ∪ X₂) hx
  have hS₂O₂ : ∀ x ∈ Algebra.adjoin B X₂, x ∈ O₂ := fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.mem_adjoin_union_range_of_mem_adjoin X₂ hx
  have hS₂e : ∀ x ∈ S₂e, x ∈ O₂e := by
    intro x hx
    refine Algebra.adjoin_induction (hx := hx) (fun z hz => ?_) (fun b => ?_) (fun x y _ _ hx hy => O₂e.add_mem hx hy)
      (fun x y _ _ hx hy => O₂e.mul_mem hx hy)
    · rcases hz with hz | hz
      · exact Algebra.subset_adjoin (Or.inl (hS₂O₂ z hz))
      · exact Algebra.subset_adjoin (Or.inr hz)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)))
  have hTint : ∀ y ∈ Algebra.adjoin B (X₁ ∪ X₂), IsIntegral S₂e y := by
    intro y hy
    refine Algebra.adjoin_induction (hx := hy) (fun z hz => ?_) (fun b => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_mem _ (Subalgebra.algebraMap_mem _ b))
      (fun x y _ _ hx hy => hx.add hy) (fun x y _ _ hx hy => hx.mul hy)
    rcases hz with hz | hz
    · exact hOI z hz
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_mem _ (Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin hz)))
  exact ⟨he0, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_subset _ O₂ hS₂O₂ heI, hTle e heT, hTle _ heT', fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_subset _ O₂e hS₂e (hOI' x hx),
    fun D => ⟨hTle _ (hf D), hTle _ (hg D), _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_subset _ O₂e hS₂e (hTint _ (hf D)),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.isIntegral_of_subset _ O₂e hS₂e (hTint _ (hg D))⟩⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.chart_sandwich_perfect_field [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X}
    (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)] (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) [IsDomain Γ(Y.variety.X, ⊤)]
    (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (h₁ : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
    (h₂ : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x))
    (O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (hO : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) (hO' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O' l') :
    ∃ e : FractionRing Γ(Y.variety.X, ⊤), e ≠ 0 ∧
      IsIntegral (Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
        Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))))) e ∧
      e ∈ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
        Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)))) ∧
      e⁻¹ ∈ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
        Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)))) ∧
      (∀ x ∈ O, IsIntegral (Algebra.adjoin k ((Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
        Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)))) : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {e⁻¹}))
          (φ₁ x)) ∧
      ∀ D, φ₁ (l D) / φ₂ (l' D) ∈ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
          φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)))) ∧
        φ₂ (l' D) / φ₁ (l D) ∈ Algebra.adjoin k (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
          φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)))) ∧
        IsIntegral (Algebra.adjoin k ((Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
          Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)))) : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {e⁻¹}))
          (φ₁ (l D) / φ₂ (l' D)) ∧
        IsIntegral (Algebra.adjoin k ((Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
          Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)))) : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪ {e⁻¹}))
          (φ₂ (l' D) / φ₁ (l D)) := by
  have hcan := G.isGoodBase.2.2.2.2.2 Y hY b₁ b₂
  have hIS₁ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W Y G.isAffine hY b₁
  have hIS₂ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W Y G.isAffine hY b₂
  obtain ⟨e, he0, heI, heT, heT', hOI, hcol⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.chart_sandwich_base R W G b₁.morphism.appTop.hom b₂.morphism.appTop.hom φ₁ φ₂ h₁ h₂ hcan.1
    hcan.2.1 hcan.2.2 (hIS₁.trans hIS₂.symm) O O' l l' hO hO'
    (Algebra.adjoin Γ(Y.variety.X, ⊤) (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤)))))
    (fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)) (fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  have hX : ∀ z ∈ φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))), IsIntegral (Algebra.adjoin Γ(Y.variety.X, ⊤)
      ((Algebra.adjoin Γ(Y.variety.X, ⊤) (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤)))) : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {e⁻¹})) z := by
    rintro _ ⟨x, hx, rfl⟩
    exact hOI x hx
  have H := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.mem_adjoin_of_integral_unit k (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤)))) (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤)))) e he0 heI
    heT heT' hX hX (f := fun D => φ₁ (l D) / φ₂ (l' D)) (g := fun D => φ₂ (l' D) / φ₁ (l D)) (fun D => (hcol D).1)
    (fun D => (hcol D).2)
  exact ⟨e, H.1, H.2.1, H.2.2.1, H.2.2.2.1, fun x hx => H.2.2.2.2.1 _ ⟨x, hx, rfl⟩, H.2.2.2.2.2⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.ChartSandwich
