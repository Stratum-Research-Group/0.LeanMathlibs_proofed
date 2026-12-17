import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.RatioSetCharts
import Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.SecondBlowupChart
import Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.RatioGenerators.SecondBlowupFiniteness
namespace Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.SecondBlowupCover
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.IsAdmissibleChart (𝔞 𝔟 Sj : Ideal A) {r : ℕ} (𝔡 : Fin r → Ideal A) (d : ℕ) (O : Subalgebra k (FractionRing A))
    (l : Fin r → FractionRing A) : Prop :=
  (∃ (c s' α : A) (δ : Fin r → A) (Of : Subalgebra k (FractionRing A)) (φ : FractionRing A),
    c ≠ 0 ∧ s' ≠ 0 ∧ α ≠ 0 ∧ (∀ D, δ D ≠ 0) ∧ c ∈ 𝔟 ^ 1 * Sj ^ 1 ∧ s' ∈ Sj ∧ α ∈ 𝔞 ^ d ∧
    (∀ D, δ D ∈ 𝔡 D) ∧
    _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (𝔟 ^ 1 * Sj ^ 1) 𝔞 Sj 𝔡 d 1 c s' α δ ⊆ Of ∧
    (∀ x ∈ Of, IsIntegral (Algebra.adjoin A (_root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (𝔟 ^ 1 * Sj ^ 1) 𝔞 Sj 𝔡 d 1 c s' α δ)) x) ∧
    φ ∈ Of ∧ φ ≠ 0 ∧ O = Algebra.adjoin k ((Of : Set (FractionRing A)) ∪ {φ⁻¹}) ∧
    ∀ D, l D = algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) α) ∧
  (∀ D, l D ≠ 0) ∧ O.FG ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter O l Sj ∧
  (∃ f ∈ 𝔟, algebraMap A (FractionRing A) f ≠ 0 ∧
    ∀ g ∈ 𝔟, algebraMap A (FractionRing A) g * (algebraMap A (FractionRing A) f)⁻¹ ∈ O) ∧
  ∃ t : FractionRing A, t ∈ O ∧ t ≠ 0 ∧
    Submodule.span O (algebraMap A (FractionRing A) '' (𝔞 : Set A)) = Submodule.span O {t} ∧
    ∀ D, l D ∈ O ∧ Submodule.span O (algebraMap A (FractionRing A) '' (𝔡 D : Set A)) = Submodule.span O {t ^ d * l D}

variable {La Ls Lb Le : List A} {N i₁ l₁ : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.algebraMap_field_mem_adjoinInv (hk : ∀ c : k, ∃ a : A, algebraMap k (FractionRing A) c = algebraMap A (FractionRing A) a)
    (F : FractionRing A) :
    ∀ c : k, algebraMap k (FractionRing A) c ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F := fun c => by
  obtain ⟨a, ha⟩ := hk c; rw [ha]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart a)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.adjoin_inv_eq_toFieldSubalgebra (hk : ∀ c : k, ∃ a : A, algebraMap k (FractionRing A) c = algebraMap A (FractionRing A) a)
    (F : FractionRing A) :
    Algebra.adjoin k (((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : Set (FractionRing A)) ∪ {F⁻¹}) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.algebraMap_field_mem_adjoinInv hk F) :=
  SetLike.coe_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.coe_adjoin_field_eq_adjoin_base hk _ _ fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart a)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.isAdmissibleChart_of [PerfectField k]
    (hk : ∀ c : k, ∃ a : A, algebraMap k (FractionRing A) c = algebraMap A (FractionRing A) a)
    (hfin : ∃ T : Finset A, ∀ a : A, algebraMap A (FractionRing A) a ∈
      Algebra.adjoin k (algebraMap A (FractionRing A) '' (T : Set A)))
    {𝔞 𝔟 Sj : Ideal A} {r d : ℕ} {𝔡 : Fin r → Ideal A}
    (hLa : Ideal.span {x | x ∈ La} = 𝔞) (hLs : Ideal.span {x | x ∈ Ls} = Sj)
    (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (hPush : ∀ C : Subalgebra A (FractionRing A), (∀ x, IsIntegral C x → x ∈ C) → ∀ t ∈ C, t ≠ 0 →
      Submodule.span C (algebraMap A (FractionRing A) '' (𝔞 : Set A)) = Submodule.span C {t} →
      ∀ D, ∀ δ ∈ 𝔡 D, algebraMap A (FractionRing A) δ * (t ^ d)⁻¹ ∈ C)
    {F : FractionRing A} (hF : F ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (hF0 : F ≠ 0) {bP : A} {δ : Fin r → A}
    {φ : FractionRing A}
    (hbP : bP ∈ 𝔟) (hbP0 : bP ≠ 0) (hδ : ∀ D, δ D ∈ 𝔡 D ∧ δ D ≠ 0)
    (hφ : φ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ) (hφ0 : φ ≠ 0)
    (hmatch : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ) φ)
    (h𝔟 : ∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
    (h𝔡 : ∀ D, ∀ c ∈ 𝔡 D, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (δ D))⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F)
    (hGO : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.algebraMap_field_mem_adjoinInv hk F))
      (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d)) Sj) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.IsAdmissibleChart 𝔞 𝔟 Sj 𝔡 d (Algebra.adjoin k (((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : Set (FractionRing A)) ∪ {F⁻¹}))
      (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d)) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.adjoin_inv_eq_toFieldSubalgebra hk F]
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hi₁
  have ha' : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (ha0 _ hm.1)
  have haI : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ∈ 𝔞 := hLa ▸ Ideal.subset_span hm.1
  have hsI : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 ∈ Sj := hLs ▸ Ideal.subset_span hm.2
  have hO₂icl : ∀ x, IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) x → x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mem_secondBlowupChart_of_isIntegral
  have hOicl : ∀ x, IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) x → x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hO₂icl hF hF0
  have hA : ∀ c ∈ 𝔞, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F := by
    intro c hc; rw [← hLa] at hc; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_first ha0 hs0 hi₁ c hc)
  have hkOf : ∀ c : k, algebraMap k (FractionRing A) c ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ :=
    fun c => by obtain ⟨a, ha⟩ := hk c; rw [ha]; exact Subalgebra.algebraMap_mem _ a
  have hδ0' : ∀ D, algebraMap A (FractionRing A) (δ D) ≠ 0 := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (hδ D).2
  have had : algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ ha'
  have hspanA : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (algebraMap A (FractionRing A) '' (𝔞 : Set A)) =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) {algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨c, hc, rfl⟩
      have e : algebraMap A (FractionRing A) c = (⟨_, hA c hc⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) •
          algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 := by
        show _ = algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ *
          algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1
        field_simp
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rintro _ rfl; exact Submodule.subset_span ⟨_, haI, rfl⟩
  have hl : ∀ D, algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F := fun D => by
    have := hPush (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hOicl _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart _)) ha' hspanA D (δ D) (hδ D).1
    rwa [div_eq_mul_inv, map_pow]
  obtain ⟨hFG, hFrac⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupFiniteness.fg_and_fractionField_adjoinInv (La := La) (Ls := Ls) (Lb := Lb) (Le := Le) (N := N)
    (i₁ := i₁) (l₁ := l₁) hk hfin F (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.algebraMap_field_mem_adjoinInv hk F)
  refine ⟨?_, fun D => div_ne_zero (hδ0' D) had, hFG, hFrac, hGO, ⟨bP, hbP, _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero hbP0, h𝔟⟩, ?_⟩
  · refine ⟨bP * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d, δ, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra _ hkOf, φ,
      mul_ne_zero hbP0 (hs0 _ hm.2), hs0 _ hm.2, pow_ne_zero _ (ha0 _ hm.1), fun D => (hδ D).2, ?_, hsI,
      Ideal.pow_mem_pow haI d, fun D => (hδ D).1, _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioSet_subset_ratioChart, _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.isIntegral_of_mem_ratioChart, hφ, hφ0, ?_, fun D => rfl⟩
    · rw [pow_one, pow_one]; exact Ideal.mul_mem_mul hbP hsI
    · apply SetLike.coe_injective
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.coe_toFieldSubalgebra, hmatch]
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.coe_adjoin_field_eq_adjoin_base hk ((_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra _ hkOf : Subalgebra k (FractionRing A)) : Set (FractionRing A)) {φ⁻¹}
        (fun a => Subalgebra.algebraMap_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.ratioChart 𝔞 𝔟 Sj 𝔡 d bP (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 δ) a)).symm
  · have haO : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart _)
    refine ⟨algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_toFieldSubalgebra.2 haO, ha', ?_,
      fun D => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_toFieldSubalgebra.2 (hl D), ?_⟩⟩
    · refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨c, hc, rfl⟩
        have e : algebraMap A (FractionRing A) c =
            (⟨_, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_toFieldSubalgebra.2 (hA c hc)⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.algebraMap_field_mem_adjoinInv hk F)) •
              algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 := by
          show _ = algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ *
            algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1
          field_simp
        rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rintro _ rfl; exact Submodule.subset_span ⟨_, haI, rfl⟩
    · have et : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d *
          (algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d)) =
          algebraMap A (FractionRing A) (δ D) := by
        rw [map_pow]; field_simp
      rw [et]
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨c, hc, rfl⟩
        have e : algebraMap A (FractionRing A) c =
            (⟨_, _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_toFieldSubalgebra.2 (h𝔡 D c hc)⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.algebraMap_field_mem_adjoinInv hk F)) •
              algebraMap A (FractionRing A) (δ D) := by
          show _ = algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (δ D))⁻¹ *
            algebraMap A (FractionRing A) (δ D)
          field_simp [hδ0' D]
        rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rintro _ rfl; exact Submodule.subset_span ⟨_, (hδ D).1, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.boundary_ratio_mem_adjoinInv {𝔞 : Ideal A} {r d : ℕ} {𝔡 : Fin r → Ideal A} (hLa : Ideal.span {x | x ∈ La} = 𝔞)
    (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length)
    (hPush : ∀ C : Subalgebra A (FractionRing A), (∀ x, IsIntegral C x → x ∈ C) → ∀ t ∈ C, t ≠ 0 →
      Submodule.span C (algebraMap A (FractionRing A) '' (𝔞 : Set A)) = Submodule.span C {t} →
      ∀ D, ∀ δ ∈ 𝔡 D, algebraMap A (FractionRing A) δ * (t ^ d)⁻¹ ∈ C)
    {F : FractionRing A} (hF : F ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) (hF0 : F ≠ 0) {δ : Fin r → A}
    (hδ : ∀ D, δ D ∈ 𝔡 D) (D : Fin r) :
    algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F := by
  have hm := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt_mem hi₁
  have ha' : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_ne_zero_of_ne_zero (ha0 _ hm.1)
  have haI : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ∈ 𝔞 := hLa ▸ Ideal.subset_span hm.1
  have hO₂icl : ∀ x, IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) x → x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mem_secondBlowupChart_of_isIntegral
  have hOicl : ∀ x, IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) x → x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hO₂icl hF hF0
  have hA : ∀ c ∈ 𝔞, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F := by
    intro c hc; rw [← hLa] at hc; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.mul_inv_mem_secondBlowupChart_of_mem_span_first ha0 hs0 hi₁ c hc)
  have haO : algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.algebraMap_mem_secondBlowupChart _)
  have hspanA : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (algebraMap A (FractionRing A) '' (𝔞 : Set A)) =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) {algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨c, hc, rfl⟩
      have e : algebraMap A (FractionRing A) c = (⟨_, hA c hc⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) •
          algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 := by
        show _ = algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1)⁻¹ *
          algebraMap A (FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1
        field_simp
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rintro _ rfl; exact Submodule.subset_span ⟨_, haI, rfl⟩
  have := hPush (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) hOicl _ haO ha' hspanA D (δ D) (hδ D)
  rwa [div_eq_mul_inv, map_pow]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.exists_admissible_cover [PerfectField k]
    (hk : ∀ c : k, ∃ a : A, algebraMap k (FractionRing A) c = algebraMap A (FractionRing A) a)
    (hfin : ∃ T : Finset A, ∀ a : A, algebraMap A (FractionRing A) a ∈
      Algebra.adjoin k (algebraMap A (FractionRing A) '' (T : Set A)))
    {e : ℕ} {𝔞 𝔟 Sj 𝔧 : Ideal A} {r d : ℕ} {𝔡 : Fin r → Ideal A} (L𝔡 : Fin r → Finset A)
    (hLa : Ideal.span {x | x ∈ La} = 𝔞) (hLs : Ideal.span {x | x ∈ Ls} = Sj)
    (hLb : Ideal.span {x | x ∈ Lb} = 𝔟) (hLe : Ideal.span {x | x ∈ Le} = Sj ^ e)
    (ha0 : ∀ x ∈ La, x ≠ 0) (hs0 : ∀ x ∈ Ls, x ≠ 0) (hb0 : ∀ x ∈ Lb, x ≠ 0) (he0 : ∀ x ∈ Le, x ≠ 0)
    (hi₁ : i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length) (hl₁ : l₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).length)
    (hbicl : (𝔟 : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * Sj))
    (hebicl : ((𝔞 ^ N * Sj ^ e : Ideal A) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet 𝔟)
    (h𝔧 : 𝔟 = 𝔞 * 𝔧) (hL𝔡 : ∀ D, Ideal.span (L𝔡 D : Set A) = 𝔡 D) (hPr : ∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 (𝔡 D))
    (hPush : ∀ C : Subalgebra A (FractionRing A), (∀ x, IsIntegral C x → x ∈ C) → ∀ t ∈ C, t ≠ 0 →
      Submodule.span C (algebraMap A (FractionRing A) '' (𝔞 : Set A)) = Submodule.span C {t} →
      ∀ D, ∀ δ ∈ 𝔡 D, algebraMap A (FractionRing A) δ * (t ^ d)⁻¹ ∈ C)
    (hGOf : ∀ (F : FractionRing A) (hF : F ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁), F ≠ 0 → ∀ (bP : A) (δ : Fin r → A),
      bP ∈ 𝔟 → bP ≠ 0 →
      (∀ D, δ D ∈ 𝔡 D ∧ δ D ≠ 0) →
      (∀ c ∈ 𝔟, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) bP)⁻¹ ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) →
      (∀ D, ∀ c ∈ 𝔡 D, algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) (δ D))⁻¹ ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) →
      ((∃ b0 ∈ Lb, algebraMap A (FractionRing A) b0 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondStepDenominator La Ls N i₁)⁻¹ =
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1 ∧
          algebraMap A (FractionRing A) bP * (algebraMap A (FractionRing A) b0)⁻¹ ∈
            _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) ∨
        ∃ e0 ∈ Le, algebraMap A (FractionRing A) e0 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).getD l₁ 1) →
      (∀ D, algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d) ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.RegularOffCenter (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.toFieldSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) F) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.algebraMap_field_mem_adjoinInv hk F))
        (fun D => algebraMap A (FractionRing A) (δ D) / algebraMap A (FractionRing A) ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.generatorPairAt La Ls i₁).1 ^ d)) Sj) :
    ∃ (n : ℕ) (f b : Fin n → FractionRing A) (O : Fin n → Subalgebra k (FractionRing A))
      (l : Fin n → Fin r → FractionRing A),
      (∀ q, f q ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁ ∧ b q ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∧ ∑ q, b q * f q = 1 ∧
      (∀ q, O q = Algebra.adjoin k (((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : Set (FractionRing A)) ∪ {(f q)⁻¹})) ∧
      ∀ q, _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.IsAdmissibleChart 𝔞 𝔟 Sj 𝔡 d (O q) (l q) := by
  classical
  obtain ⟨s, hspan, hadm⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.exists_finset_span_eq_top_of_forall_prime (R := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁)
    (fun g => ∃ l : Fin r → FractionRing A,
      _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.IsAdmissibleChart 𝔞 𝔟 Sj 𝔡 d (Algebra.adjoin k (((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : Set (FractionRing A)) ∪
        {(g : FractionRing A)⁻¹})) l)
    (fun P hP => by
      obtain ⟨F, hF, hFP, hF0, bP, δ, φ, hbP, hbP0, hδ, hφ, hφ0, hmatch, h𝔟, h𝔡, htype⟩ :=
        _root_.Desingularization.FunctorialResolution.LaurentCharts.RatioSetCharts.exists_ratio_chart_at_prime (d := d) L𝔡 hLa hLs hLb hLe ha0 hs0 hb0 he0 hi₁ hl₁ hbicl hebicl h𝔧 hL𝔡 hPr P
      have hl := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.boundary_ratio_mem_adjoinInv hLa ha0 hs0 hi₁ hPush hF hF0 (fun D => (hδ D).1) D
      exact ⟨⟨F, hF⟩, hFP, _, _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.isAdmissibleChart_of hk hfin hLa hLs ha0 hs0 hi₁ hPush hF hF0 hbP hbP0 hδ hφ hφ0 hmatch h𝔟 h𝔡
        (hGOf F hF hF0 bP δ hbP hbP0 hδ h𝔟 h𝔡 htype hl)⟩)
  have h1 : (1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) ∈ Ideal.span (s : Set (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁)) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_finset'.1 h1
  let eq := (Fintype.equivFin (s : Set (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁))).symm
  choose l hl using fun (q : Fin (Fintype.card (s : Set (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁)))) => hadm _ (eq q).2
  refine ⟨Fintype.card (s : Set (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁)),
    fun q => ((eq q : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : FractionRing A), fun q => (μ (eq q) : FractionRing A),
    fun q => Algebra.adjoin k (((_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : Set (FractionRing A)) ∪
      {((eq q : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : FractionRing A)⁻¹}), l,
    fun q => ⟨(eq q : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁).2, (μ (eq q)).2⟩, ?_, fun q => rfl, hl⟩
  have h2 : ∑ q, (μ (eq q) : FractionRing A) * ((eq q : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : FractionRing A) =
      ∑ x : (s : Set (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁)),
        (μ x : FractionRing A) * ((x : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : FractionRing A) :=
    Equiv.sum_comp eq (fun x : (s : Set (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁)) =>
      (μ x : FractionRing A) * ((x : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart La Ls Lb Le N i₁ l₁) : FractionRing A))
  rw [h2]
  let ι := (_root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupChart.secondBlowupChart
    La Ls Lb Le N i₁ l₁).val.toRingHom
  have h3 := congrArg ι hμ
  simp only [smul_eq_mul, RingHom.map_finsetSum, RingHom.map_mul, RingHom.map_one] at h3
  exact h3

end

end Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.SecondBlowupCover
