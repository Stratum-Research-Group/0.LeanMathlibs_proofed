import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.PrincipalChartGenerators
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

namespace CubeBlowupLiesOverBlowup
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem cubeChartOfGenerator_le_of_isNormal (hB : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') {ι : Type} {v : ι → K'} {N : ι → ℕ} {A : Subalgebra k K}
    {g : K} {y' : Subalgebra k K'} (hA : A.map i ≤ y') (hv : ∀ a, v a ∈ y') (hw : ∀ a, i g ^ N a / v a ∈ y')
    (hy' : BirationalAlgebra.IsNormal y') : cubeChartOfGenerator i A g v N ≤ y' := by
  apply normalize_le_of_isNormal hB _ hy'
  rw [Algebra.adjoin_le_iff]
  rintro x ((hx | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · exact hA hx
  · exact hv a
  · exact hw a

theorem cubeChartOfGenerator_mono (hB : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (N : ι → ℕ) {A B : Subalgebra k K}
    (g : K) (h : A ≤ B) : cubeChartOfGenerator i A g v N ≤ cubeChartOfGenerator i B g v N :=
  normalize_mono hB (Algebra.adjoin_mono (Set.union_subset_union_left _
    (Set.union_subset_union_left _ (fun _ hx => Subalgebra.map_mono h hx))))

end CubeBlowupLiesOverBlowup

open Desingularization.SemistableReduction.BallFamilies.CubeBlowupLiesOverBlowup in
theorem cubeBlowupLiesOverBlowup_of_infinite_perfect (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint k) (hCubeChartsOverPrincipalChart : CubeChartsOverPrincipalChart k) (hQP : CubePullbackIdeals k)
    (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) : CubeBlowupLiesOverBlowup k := by
  intro K K' _ _ _ _ i ι _ v N j F hQV hPP s hs y' hy'
  have hX := F.var
  have hπ := F.idl
  have hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R := hPP
  have hXo : Desingularization.LogRegularModels.IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  obtain ⟨hX'v, hQP'⟩ := hQP i ι v N F hQV hPP
  obtain ⟨hJ', -, -⟩ := hQP' s hs.1
  obtain ⟨hNv', hNmod', hNpr', -⟩ := hN.var hX'v hJ'
  obtain ⟨R', hR'X', hdy'R'⟩ := hNmod'.1 y' hy'
  obtain ⟨R₀, hR₀X, hdR'R₀, -, -, -, -, -, hgR', -⟩ := hCubePointOverUniquePoint i ι v N F.X F.π hQV hX hπ hPr R' hR'X'
  obtain ⟨hy'loc, hy'nor⟩ := isLocalSubalgebra_and_isNormal_of_mem_variety hB hV hNv' hy'
  have hSloc := isLocalSubalgebra_comap i hy'loc
  have hSnor := isNormal_comap i hy'nor
  have hdy'R₀ : Desingularization.LogRegularModels.Dominates y' (R₀.map i) := dominates_trans hdy'R' hdR'R₀
  have hdSR₀ := dominates_comap_of_dominates_map i hdy'R₀
  have hpc := pullAlong_cubeExtensionSpace_eq_spanIn_image hCubePointOverUniquePoint hV i hQV hX hπ hPr hSloc hR₀X hR'X' hdy'R' hdR'R₀
  obtain ⟨-, -, T₁, -, ⟨f₁, hf₁T, hf₁0⟩, hsT⟩ := hI.at_pt hXo hs.1 hR₀X
  have hf₁ : f₁ ∈ s R₀ := hsT ▸ subset_spanIn _ _ hf₁T
  obtain ⟨g', hg'⟩ := hNpr' y' hy'
  rw [hpc s] at hg'
  have hg'0 : g' ≠ 0 := by
    rintro rfl
    have : i f₁ ∈ Desingularization.LogRegularModels.spanIn y' {(0 : K')} := hg' ▸ subset_spanIn y' _ ⟨f₁, hf₁, rfl⟩
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.1 this
    rw [mul_zero] at hc
    exact hf₁0 ((map_eq_zero_iff i i.toRingHom.injective).mp hc)
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht0, htg⟩ := hB.gen_of_princ hy'loc hg'0 hg'
  have ht₀0 : t₀ ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have hSpr : Desingularization.LogRegularModels.spanIn (y'.comap i) (s R₀) = Desingularization.LogRegularModels.spanIn (y'.comap i) {t₀} :=
    spanIn_comap_eq_spanIn_singleton_of_map_mem i ht₀ ht₀0 (fun f hf => htg ▸ subset_spanIn y' _ ⟨f, hf, rfl⟩)
  obtain ⟨y, hy, hdSy⟩ := hN.up hX hs.1 hR₀X hSloc hSnor hdSR₀ ⟨t₀, hSpr⟩
  obtain ⟨hNv, hNmod, hNpr, -⟩ := hN.var hX hs.1
  obtain ⟨hyloc, -⟩ := isLocalSubalgebra_and_isNormal_of_mem_variety hB hV hNv hy
  obtain ⟨R₁, hR₁X, hdyR₁⟩ := hNmod.1 y hy
  have hR₁ : R₁ = R₀ := hV.dom_eq hX hR₁X hR₀X hSloc (dominates_trans hdSy hdyR₁) hdSR₀
  rw [hR₁] at hdyR₁
  have hR₀y : R₀ ≤ y := hdyR₁.1
  have hdy'y := dominates_map_of_dominates_comap i hdSy
  have hpy : ∀ J, Desingularization.LogRegularModels.pullback F.X J y = Desingularization.LogRegularModels.spanIn y (J R₀) := fun J => hI.pull_at hX hR₀X hyloc hdyR₁
  refine ⟨y, hy, hdy'y, ?_, ?_, ?_⟩
  · intro y₁ hy₁ hd₁
    exact hV.dom_eq hNv hy₁ hy hSloc (dominates_comap_of_dominates_map i hd₁) hdSy
  swap
  · intro J
    rw [hpc J, hpy J, spanIn_image_spanIn i hdy'y.1]
  obtain ⟨A₀, g, hA₀, hA₀X, hR₀A₀, hgA₀, hg0, hπg⟩ := exists_chart_generator_of_isPrincipalAt hB hV hX hπ hR₀X (hPr R₀ hR₀X)
  have hA₀R₀ := le_of_mem_spec hB hR₀A₀
  obtain ⟨S₀, -, hS₀A, ⟨f₂, hf₂S, hf₂0⟩, hsS₀⟩ := hs.1 A₀ hA₀ hA₀X
  obtain ⟨-, hC'spec, -⟩ := hCubeChartsOverPrincipalChart i ι v N F.X F.π A₀ g hQV hX hπ hA₀ hA₀X hgA₀ hg0 hπg
  have hvR' := (hgR' g (hπg R₀ hR₀A₀)).2
  have hv : ∀ a, v a ∈ y' := fun a => hdy'R'.1 (hvR' a).1
  have hw : ∀ a, i g ^ N a / v a ∈ y' := fun a => hdy'R'.1 (hvR' a).2.2.1
  have hC'y' : cubeChartOfGenerator i A₀ g v N ≤ y' :=
    cubeChartOfGenerator_le_of_isNormal hB i (fun x hx => hdy'R₀.1 (Subalgebra.map_mono hA₀R₀ hx)) hv hw hy'nor
  have hC'X' : Desingularization.LogRegularModels.spec (cubeChartOfGenerator i A₀ g v N) ⊆ cubeExtensionSpace i F.X F.π v N := by
    rw [hC'spec]; exact fun R h => h.1
  have hgen : IsGeneratedOn (cubeChartOfGenerator i A₀ g v N) (pullAlong i F.X s) (i '' S₀) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact le_normalize _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨f, hS₀A hf, rfl⟩)))
    · intro R'' hR''
      rw [hC'spec] at hR''
      obtain ⟨hR''X', R, hRA₀, hdR''R⟩ := hR''
      obtain ⟨R₂, -, -, -, huniq, -, -, hpull, -, -⟩ := hCubePointOverUniquePoint i ι v N F.X F.π hQV hX hπ hPr R'' hR''X'
      have hRR : R = R₂ := huniq R (hA₀X hRA₀) hdR''R
      rw [hpull s, ← hRR, hsS₀ R hRA₀, spanIn_image_spanIn i hdR''R.1]
  obtain ⟨_, ⟨f₀, hf₀S, rfl⟩, hf₀0, hy'blc⟩ := (hN.charts hX'v hC'X' hgen).1 ⟨hy', hC'y'⟩
  have hf₀0' : f₀ ≠ 0 := fun h => hf₀0 (by rw [h, map_zero])
  have hblcy' := le_of_mem_spec hB hy'blc
  have hfS : ∀ f ∈ S₀, f / f₀ ∈ y'.comap i := by
    intro f hf
    show i (f / f₀) ∈ y'
    rw [map_div₀]
    exact hblcy' (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨i f, ⟨f, hf, rfl⟩, rfl⟩)))
  have hpys : Desingularization.LogRegularModels.pullback F.X s y = Desingularization.LogRegularModels.spanIn y S₀ := by rw [hpy s, hsS₀ R₀ hR₀A₀, spanIn_spanIn_of_le hR₀y]
  obtain ⟨h, hh⟩ := hNpr y hy
  rw [hpys] at hh
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : f₂ ∈ Desingularization.LogRegularModels.spanIn y {(0 : K)} := hh ▸ subset_spanIn y S₀ hf₂S
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.1 this
    exact hf₂0 (by rw [hc, mul_zero])
  obtain ⟨t₁, ht₁S, ht₁0, ht₁⟩ := hB.gen_of_princ hyloc hh0 hh
  have hft₁ : ∀ f ∈ S₀, f / t₁ ∈ y := by
    intro f hf
    obtain ⟨c, hc, he⟩ := mem_spanIn_singleton.1 (ht₁ ▸ subset_spanIn y S₀ hf)
    rw [he, mul_div_cancel_right₀ _ ht₁0]; exact hc
  have hunit : t₁ / f₀ ∈ y := by
    by_contra hn
    have hm : f₀ / t₁ ∈ Desingularization.LogRegularModels.nonUnits y := ⟨hft₁ f₀ hf₀S, fun hu => hn (by have := hu.2.2; rwa [inv_div] at this)⟩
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
    unfold BirationalAlgebra.normalizedBlowupChart
    apply normalize_le_of_isNormal hB _ (isNormal_normalize hB _)
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨_, ⟨f, hf, rfl⟩, rfl⟩)
    · exact cubeChartOfGenerator_mono hB i v N g (hA₀R₀.trans hR₀y) hx
    · show i f / i f₀ ∈ cubeChartOfGenerator i y g v N
      rw [← map_div₀]
      exact le_normalize _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨f / f₀, hfy f hf, rfl⟩)))
  refine ⟨g, hR₀y (hA₀R₀ hgA₀), hg0, ?_, hB.mid hy'blc hblcQ hQy'⟩
  rw [hpy F.π, hπg R₀ hR₀A₀, spanIn_spanIn_of_le hR₀y]

end Desingularization.SemistableReduction.BallFamilies
