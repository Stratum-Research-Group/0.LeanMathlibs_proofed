import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PullbackIdealPrincipalCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace CubeBlowupLiesOverBlowup
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem cubeChartOfGenerator_le_of_isNormal (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {ι : Type} {v : ι → K'} {N : ι → ℕ} {A : Subalgebra vk.integer K}
    {g : K} {y' : Subalgebra vk.integer K'} (hA : A.map (i.restrictScalars vk.integer) ≤ y') (hv : ∀ a, v a ∈ y') (hw : ∀ a, i g ^ N a / v a ∈ y')
    (hy' : CommutativeAlgebra.IsNormal y') : cubeChartOfGenerator i A g v N ≤ y' := by
  apply normalization_le_of_isNormal hB _ hy'
  rw [Algebra.adjoin_le_iff]
  rintro x ((hx | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · exact hA hx
  · exact hv a
  · exact hw a

theorem cubeChartOfGenerator_mono (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (N : ι → ℕ) {A B : Subalgebra vk.integer K}
    (g : K) (h : A ≤ B) : cubeChartOfGenerator i A g v N ≤ cubeChartOfGenerator i B g v N :=
  normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union_left _
    (Set.union_subset_union_left _ (fun _ hx => Subalgebra.map_mono h hx))))

end CubeBlowupLiesOverBlowup

open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeBlowupLiesOverBlowup in
theorem cubeBlowupLiesOverBlowup_of_normalizedBlowupProperties (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint vk) (hCubeChartsOverPrincipalChart : CubeChartsOverPrincipalChart vk) (hQP : CubePullbackIdeals vk)
    (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) : CubeBlowupLiesOverBlowup vk := by
  intro K K' _ _ _ _ i ι _ v N j F hQV hPP s hs y' hy'
  have hX := F.var
  have hπ := F.idl
  have hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R := hPP
  have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  obtain ⟨hX'v, hQP'⟩ := hQP i ι v N F hQV hPP
  obtain ⟨hJ', -, -⟩ := hQP' s hs.1
  obtain ⟨hNv', hNmod', hNpr', -⟩ := hN.var hX'v hJ'
  obtain ⟨R', hR'X', hdy'R'⟩ := hNmod'.1 y' hy'
  obtain ⟨R₀, hR₀X, hdR'R₀, -, -, -, -, -, hgR', -⟩ := hCubePointOverUniquePoint i ι v N F.X F.π hQV hX hπ hPr R' hR'X'
  obtain ⟨hy'loc, hy'nor⟩ := isLocalSubalgebra_and_isNormal_of_mem hB hV hNv' hy'
  have hSloc := isLocalSubalgebra_comap i hy'loc
  have hSnor := isNormal_comap i hy'nor
  have hdy'R₀ : Dominates y' (R₀.map (i.restrictScalars vk.integer)) := dominates_trans hdy'R' hdR'R₀
  have hdSR₀ := dominates_comap_of_dominates_map i hdy'R₀
  have hpc := pullback_pullbackIdeal_eq_span_image hCubePointOverUniquePoint hV i hQV hX hπ hPr hSloc hR₀X hR'X' hdy'R' hdR'R₀
  obtain ⟨-, -, T₁, -, ⟨f₁, hf₁T, hf₁0⟩, hsT⟩ := hI.at_pt hXo hs.1 hR₀X
  have hf₁ : f₁ ∈ s R₀ := hsT ▸ subset_span _ _ hf₁T
  obtain ⟨g', hg'⟩ := hNpr' y' hy'
  rw [hpc s] at hg'
  have hg'0 : g' ≠ 0 := by
    rintro rfl
    have : i f₁ ∈ span y' {(0 : K')} := hg' ▸ subset_span y' _ ⟨f₁, hf₁, rfl⟩
    obtain ⟨c, -, hc⟩ := mem_span_singleton.1 this
    rw [mul_zero] at hc
    exact hf₁0 ((map_eq_zero_iff i i.toRingHom.injective).mp hc)
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht0, htg⟩ := hB.gen_of_princ hy'loc hg'0 hg'
  have ht₀0 : t₀ ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have hSpr : span (y'.comap (i.restrictScalars vk.integer)) (s R₀) = span (y'.comap (i.restrictScalars vk.integer)) {t₀} :=
    span_comap_eq_span_singleton_of_apply_mem_span i ht₀ ht₀0 (fun f hf => htg ▸ subset_span y' _ ⟨f, hf, rfl⟩)
  obtain ⟨y, hy, hdSy⟩ := hN.up hX hs.1 hR₀X hSloc hSnor hdSR₀ ⟨t₀, hSpr⟩
  obtain ⟨hNv, hNmod, hNpr, -⟩ := hN.var hX hs.1
  obtain ⟨hyloc, -⟩ := isLocalSubalgebra_and_isNormal_of_mem hB hV hNv hy
  obtain ⟨R₁, hR₁X, hdyR₁⟩ := hNmod.1 y hy
  have hR₁ : R₁ = R₀ := hV.dom_eq hX hR₁X hR₀X hSloc (dominates_trans hdSy hdyR₁) hdSR₀
  rw [hR₁] at hdyR₁
  have hR₀y : R₀ ≤ y := hdyR₁.1
  have hdy'y := dominates_map_of_dominates_comap i hdSy
  have hpy : ∀ J, pullback F.X J y = span y (J R₀) := fun J => hI.pull_at hX hR₀X hyloc hdyR₁
  refine ⟨y, hy, hdy'y, ?_, ?_, ?_⟩
  · intro y₁ hy₁ hd₁
    exact hV.dom_eq hNv hy₁ hy hSloc (dominates_comap_of_dominates_map i hd₁) hdSy
  swap
  · intro J
    rw [hpc J, hpy J, span_image_span i hdy'y.1]
  obtain ⟨A₀, g, hA₀, hA₀X, hR₀A₀, hgA₀, hg0, hπg⟩ := exists_affineChart_eq_span_singleton_of_isPrincipalAt hB hV hX hπ hR₀X (hPr R₀ hR₀X)
  have hA₀R₀ := le_of_mem_spec hB hR₀A₀
  obtain ⟨S₀, -, hS₀A, ⟨f₂, hf₂S, hf₂0⟩, hsS₀⟩ := hs.1 A₀ hA₀ hA₀X
  obtain ⟨-, hC'spec, -⟩ := hCubeChartsOverPrincipalChart i ι v N F.X F.π A₀ g hQV hX hπ hA₀ hA₀X hgA₀ hg0 hπg
  have hvR' := (hgR' g (hπg R₀ hR₀A₀)).2
  have hv : ∀ a, v a ∈ y' := fun a => hdy'R'.1 (hvR' a).1
  have hw : ∀ a, i g ^ N a / v a ∈ y' := fun a => hdy'R'.1 (hvR' a).2.2.1
  have hC'y' : cubeChartOfGenerator i A₀ g v N ≤ y' :=
    cubeChartOfGenerator_le_of_isNormal hB i (fun x hx => hdy'R₀.1 (Subalgebra.map_mono hA₀R₀ hx)) hv hw hy'nor
  have hC'X' : spec (cubeChartOfGenerator i A₀ g v N) ⊆ cubeModelSpace i F.X F.π v N := by
    rw [hC'spec]; exact fun R h => h.1
  have hgen : IsGeneratedOn (cubeChartOfGenerator i A₀ g v N) (pullbackIdeal i F.X s) (i '' S₀) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨f, hS₀A hf, rfl⟩)))
    · intro R'' hR''
      rw [hC'spec] at hR''
      obtain ⟨hR''X', R, hRA₀, hdR''R⟩ := hR''
      obtain ⟨R₂, -, -, -, huniq, -, -, hpull, -, -⟩ := hCubePointOverUniquePoint i ι v N F.X F.π hQV hX hπ hPr R'' hR''X'
      have hRR : R = R₂ := huniq R (hA₀X hRA₀) hdR''R
      rw [hpull s, ← hRR, hsS₀ R hRA₀, span_image_span i hdR''R.1]
  obtain ⟨_, ⟨f₀, hf₀S, rfl⟩, hf₀0, hy'blc⟩ := (hN.charts hX'v hC'X' hgen).1 ⟨hy', hC'y'⟩
  have hf₀0' : f₀ ≠ 0 := fun h => hf₀0 (by rw [h, map_zero])
  have hblcy' := le_of_mem_spec hB hy'blc
  have hfS : ∀ f ∈ S₀, f / f₀ ∈ y'.comap (i.restrictScalars vk.integer) := by
    intro f hf
    show i (f / f₀) ∈ y'
    rw [map_div₀]
    exact hblcy' (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨i f, ⟨f, hf, rfl⟩, rfl⟩)))
  have hpys : pullback F.X s y = span y S₀ := by rw [hpy s, hsS₀ R₀ hR₀A₀, span_span_of_le hR₀y]
  obtain ⟨h, hh⟩ := hNpr y hy
  rw [hpys] at hh
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : f₂ ∈ span y {(0 : K)} := hh ▸ subset_span y S₀ hf₂S
    obtain ⟨c, -, hc⟩ := mem_span_singleton.1 this
    exact hf₂0 (by rw [hc, mul_zero])
  obtain ⟨t₁, ht₁S, ht₁0, ht₁⟩ := hB.gen_of_princ hyloc hh0 hh
  have hft₁ : ∀ f ∈ S₀, f / t₁ ∈ y := by
    intro f hf
    obtain ⟨c, hc, he⟩ := mem_span_singleton.1 (ht₁ ▸ subset_span y S₀ hf)
    rw [he, mul_div_cancel_right₀ _ ht₁0]; exact hc
  have hunit : t₁ / f₀ ∈ y := by
    by_contra hn
    have hm : f₀ / t₁ ∈ nonunitsIn y := ⟨hft₁ f₀ hf₀S, fun hu => hn (by have := hu.2.2; rwa [inv_div] at this)⟩
    obtain ⟨-, hnu⟩ := hdSy.2 hm
    apply hnu
    refine ⟨hdSy.1 (hft₁ f₀ hf₀S), div_ne_zero hf₀0' ht₁0, ?_⟩
    rw [inv_div]; exact hfS t₁ ht₁S
  have hfy : ∀ f ∈ S₀, f / f₀ ∈ y := by
    intro f hf
    have : f / f₀ = f / t₁ * (t₁ / f₀) := by field_simp
    rw [this]; exact y.mul_mem (hft₁ f hf) hunit
  have hQy' : cubeChartOfGenerator i y g v N ≤ y' := cubeChartOfGenerator_le_of_isNormal hB i hdy'y.1 hv hw hy'nor
  have hblcQ : normalizedBlowupChart (cubeChartOfGenerator i A₀ g v N) (i '' S₀) (i f₀) ≤ cubeChartOfGenerator i y g v N := by
    unfold CommutativeAlgebra.normalizedBlowupChart
    apply normalization_le_of_isNormal hB _ (isNormal_normalization hB _)
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨_, ⟨f, hf, rfl⟩, rfl⟩)
    · exact cubeChartOfGenerator_mono hB i v N g (hA₀R₀.trans hR₀y) hx
    · show i f / i f₀ ∈ cubeChartOfGenerator i y g v N
      rw [← map_div₀]
      exact le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨f / f₀, hfy f hf, rfl⟩)))
  refine ⟨g, hR₀y (hA₀R₀ hgA₀), hg0, ?_, hB.mid hy'blc hblcQ hQy'⟩
  rw [hpy F.π, hπg R₀ hR₀A₀, span_span_of_le hR₀y]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
