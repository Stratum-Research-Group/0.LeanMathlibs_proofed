import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.IntegralClosureIdealSeminorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨s, -, -, hch, rfl⟩ := hW.1
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hch A hA, hRA, Set.subset_biUnion_of_mem hA⟩

theorem toFun_prod_pow_pos {K : Type u} [Field K] [Algebra k K] (w : GlobalPresentations.SeminormPoint k K) {ι : Type} [Fintype ι] (x : ι → K)
    (hx : ∀ b, x b ∈ w.R) (hp : ∀ b, 0 < w.v (x b)) (n : ℕ) : 0 < w.v ((∏ b, x b) ^ n) := by
  classical
  have hmem : ∀ s : Finset ι, (∏ b ∈ s, x b) ∈ w.R := fun s => w.R.prod_mem fun b _ => hx b
  have hpos : ∀ s : Finset ι, 0 < w.v (∏ b ∈ s, x b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, w.one]; exact one_pos
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, w.mul _ (hx a) _ (hmem s)]
      exact mul_pos (hp a) ih
  induction n with
  | zero => rw [pow_zero, w.one]; exact one_pos
  | succ n ih =>
    rw [pow_succ, w.mul _ (w.R.pow_mem (hmem _) n) _ (hmem _)]
    exact mul_pos ih (hpos _)

theorem toFun_pos_of_div_mem_of_mem_tube (hL : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {Ξ₁ : IdealSheaf k A.K} (hΞ : A.F.IsAdmissibleIdeal A.space Ξ₁) {ζ : A.Point} (hζ : ζ ∈ A.F.tube A.space)
    {Rc y : Subalgebra k A.K} (hRc : Rc ∈ A.space) (hcRc : ζ.HasCenterOn Rc) (hcy : ζ.HasCenterOn y) {j : A.K} (hj : j ∈ Rc)
    (hj0 : j ≠ 0) (hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y) : 0 < ζ.v j := by
  have hpos : 0 < idealNorm A.space Ξ₁ ζ :=
    hL.model.pos (hL.model.self A.F).1 (isOpenIn_self A.F.var) hΞ.1 hΞ.2.2 hζ
  obtain ⟨hsub, -, T, hT, hTne, heq⟩ := hL.idls.at_pt (isOpenIn_self A.F.var) hΞ.1 hRc
  have hTs : T ⊆ Rc := fun x hx => hsub (by rw [heq]; exact Submodule.subset_span hx)
  have hTne' : T.Nonempty := let ⟨f, hf, _⟩ := hTne; ⟨f, hf⟩
  obtain ⟨⟨g, hg, hng⟩, -⟩ := hL.valuation_point.norm A.F.var hRc hcRc hT hTne' hTs heq
  have hgΞ : g ∈ Ξ₁ Rc := by rw [heq]; exact Submodule.subset_span hg
  have hR := hcRc.1
  have hay : g / j ∈ ζ.R := hcy.1 (hyj g hgΞ)
  have e : g = g / j * j := by field_simp
  have hvg : ζ.v g ≤ ζ.v j := by
    rw [e, ζ.mul _ hay _ (hR hj)]
    exact mul_le_of_le_one_left (ζ.nonneg _) ((hcy.2 _ (hyj g hgΞ)).1)
  rw [← hng] at hvg
  linarith

theorem map_mem_of_mem_spec_cubeChartOfGenerator (hB : SubalgebraSpecProperties k) {A₀ Ac A₁ : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    {i₁ : A₀.K →ₐ[k] A₁.K} (κ : Ac.K →ₐ[k] A₁.K) (u : ι → A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = u b) {ζ : Ac.Point} {η₁ : A₁.Point} (hrk : IsRestriction κ η₁ ζ) {RX : Subalgebra k A₀.K}
    {px : A₀.K} {Rc : Subalgebra k Ac.K} {R₁ R : Subalgebra k A₁.K} (hR₁R : R₁ ≤ R) (hRn : IsNormal R)
    (hcR : η₁.HasCenterOn R) (hcRc : ζ.HasCenterOn Rc)
    (hspec : Rc ∈ spec (cubeChartOfGenerator ic RX px μ (fun _ => 1))) (hRX : ∀ x ∈ RX, i₁ x ∈ R₁)
    (hu : ∀ b, u b ∈ R₁ ∧ i₁ px / u b ∈ R₁) : ∀ x ∈ Rc, κ x ∈ R := by
  have hgen : ∀ x ∈ Algebra.adjoin k ((RX.map ic : Set Ac.K) ∪ Set.range μ ∪
      Set.range (fun a => ic px ^ (fun _ => 1) a / μ a)), κ x ∈ R := by
    have : Algebra.adjoin k ((RX.map ic : Set Ac.K) ∪ Set.range μ ∪
        Set.range (fun a => ic px ^ (fun _ => 1) a / μ a)) ≤ R.comap κ := by
      rw [Algebra.adjoin_le_iff]
      rintro x ((⟨y, hy, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩)
      · show κ (ic y) ∈ R; rw [hκ1]; exact hR₁R (hRX y hy)
      · show κ (μ b) ∈ R; rw [hκ2]; exact hR₁R (hu b).1
      · show κ (ic px ^ 1 / μ b) ∈ R
        rw [pow_one, map_div₀, hκ1, hκ2]; exact hR₁R (hu b).2
    exact fun x hx => this hx
  refine map_mem_of_mem_spec_of_isUnitIn hB κ hspec (apply_mem_of_mem_normalize κ hRn hgen) (fun b hb hub => ?_)
  have hbR := apply_mem_of_mem_normalize κ hRn hgen b hb
  refine isUnitIn_of_toFun_eq_one hcR hbR ?_
  rw [← hrk.2 b]
  exact toFun_eq_one_of_isUnitIn hcRc hub
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
