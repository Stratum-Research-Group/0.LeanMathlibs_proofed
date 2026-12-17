import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.PushedIdealDivisibility.Normality.PushedIdealDivisibility
import Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.SecondBlowupCover
import Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.LocalParameters.SecondBlowupRegularity
import Desingularization.FunctorialResolution.LaurentCharts.SecondChartRegularity.SecondChartRegularity
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ChainSetups
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.SecondLevelCover
universe u

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.second_level_cover_of_regularOffCenter (hGP : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondChartRegularity.RegularOffCenterOnPieces.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondChartsCoveredByAdmissible.{u} := by
  intro k _ _ p _ _ s j R W w G C La Ls Lb Le N e hSet i₁ hi₁ l₁ hl₁
  letI : IsDomain Γ(W.variety.X, ⊤) := G.isDomain
  have hL := hSet.2.2.2.2.2
  have hPB := G.isGoodBase.2.2.2.2.1
  have hPushed := G.isGoodBase.2.2.1
  obtain ⟨𝔧, h𝔧⟩ := hPB.1
  have hk : ∀ c : k, ∃ a : Γ(W.variety.X, ⊤), algebraMap k (FractionRing Γ(W.variety.X, ⊤)) c =
      algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a :=
    fun c => ⟨((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.variety.s.appTop).hom c, rfl⟩
  letI : Algebra k Γ(W.variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra W
  have hft : Algebra.FiniteType k Γ(W.variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.finiteType_sections W G.isAffine
  have hfin : ∃ T : Finset Γ(W.variety.X, ⊤), ∀ a : Γ(W.variety.X, ⊤), algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈
      Algebra.adjoin k (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) '' (T : Set Γ(W.variety.X, ⊤))) := by
    obtain ⟨T, hT⟩ := hft.out
    refine ⟨T, fun a => ?_⟩
    let φ : Γ(W.variety.X, ⊤) →ₐ[k] FractionRing Γ(W.variety.X, ⊤) :=
      { toRingHom := algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), commutes' := fun c => rfl }
    have ha : a ∈ Algebra.adjoin k (T : Set Γ(W.variety.X, ⊤)) := by rw [hT]; exact Algebra.mem_top
    have hm : φ a ∈ (Algebra.adjoin k (T : Set Γ(W.variety.X, ⊤))).map φ := Subalgebra.mem_map.2 ⟨a, ha, rfl⟩
    rw [AlgHom.map_adjoin] at hm
    exact hm
  have hnoeth : IsNoetherianRing Γ(W.variety.X, ⊤) := Algebra.FiniteType.isNoetherianRing k Γ(W.variety.X, ⊤)
  have hfg : ∀ D, ∃ T : Finset Γ(W.variety.X, ⊤), Ideal.span (T : Set Γ(W.variety.X, ⊤)) = G.componentIdeal D :=
    fun D => IsNoetherian.noetherian (G.componentIdeal D)
  choose L𝔡 hL𝔡 using hfg
  have hPush : ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), (∀ x, IsIntegral C x → x ∈ C) →
      ∀ t ∈ C, t ≠ 0 → Submodule.span C (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) '' (G.baseIdeal : Set _)) =
        Submodule.span C {t} → ∀ D, ∀ δ ∈ G.componentIdeal D,
          algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) δ * (t ^ G.degree)⁻¹ ∈ C :=
    fun C hC t ht ht0 hsp D δ hδ =>
      _root_.Desingularization.FunctorialResolution.LaurentCharts.PushedIdealDivisibility.mul_inv_pow_mem_of_pushed R W G.isAffine G.baseIdeal G.componentIndex G.degree G.componentIdeal hPushed C hC t ht ht0 hsp D δ hδ
  obtain ⟨n, f, b, O, l, h1, h2, h3, h4⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupCover.exists_admissible_cover (La := La) (Ls := Ls) (Lb := Lb) (Le := Le) (N := N)
    (i₁ := i₁) (l₁ := l₁) (k := k) hk hfin L𝔡 hL.1.2.2 hL.2.1.2.2 hL.2.2.1.2.2 hL.2.2.2.1.2.2 hL.1.2.1 hL.2.1.2.1
    hL.2.2.1.2.1 hL.2.2.2.1.2.1 hi₁ hl₁ hL.2.2.2.2.2 hL.2.2.2.2.1 h𝔧 hL𝔡 hPB.2.2.2.2.2.2.1 hPush
    (fun F hF hF0 bP δ hbP hbP0 hδ h𝔟 h𝔡 htype hl => hGP _ k hk La Ls Lb Le N i₁ l₁ e G.baseIdeal G.chartIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) 𝔧 G.rank G.degree G.componentIdeal
      hL.1.2.2 hL.2.1.2.2 hL.2.2.1.2.2 hL.2.2.2.1.2.2 hL.1.2.1 hL.2.1.2.1 hL.2.2.1.2.1 hL.2.2.2.1.2.1 hi₁ hl₁
      hL.2.2.2.2.2 hL.2.2.2.2.1 h𝔧 hPB.2.2.1 F hF hF0 bP δ hbP hbP0 hδ h𝔟 h𝔡 htype hl)
  exact ⟨n, f, b, O, l, h1, h2, h3, h4⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.second_level_cover : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondChartsCoveredByAdmissible.{u} := _root_.Desingularization.FunctorialResolution.LaurentCharts.second_level_cover_of_regularOffCenter _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondBlowupRegularity.regular_off_center_on_pieces

end

end Desingularization.FunctorialResolution.LaurentCharts.SecondLevelCover
