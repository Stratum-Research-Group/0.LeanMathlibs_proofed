import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.DominatedBoundaryIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : IdealSheaf k Ac.K} {J₀ : IdealSheaf k A₀.K} {Q : Set (ι → ℝ)}

theorem T_eq_apply_T_of_ind {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι' : Type} {i : K →ₐ[k] K'}
    {v : ι' → K'} {p : LocalPresentation k K} {p' : LocalPresentation k K'} (h : InducesFixingVariables i v p p') : p'.T = i p.T := by
  obtain ⟨-, -, ⟨hT, e⟩, -⟩ := h.1
  exact e

theorem isGaussExtension_mem_tube_isGaussPoint (hGC : GaussPointsOfCubes k) (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) {r : ι → ℝ} (hr : r ∈ Q) {ζ : Ac.Point}
    (hζ : IsGaussExtension ic μ r η ζ) : ζ ∈ Ac.F.tube Ac.space ∧ IsGaussPoint Ac ζ := by
  have hr' : ∀ b : ι, A₀.idealNorm A₀.F.π η ^ (fun _ => 1) b ≤ r b ∧ r b ≤ 1 := by
    intro b
    have hb := hin.rng r hr b
    rw [idealNorm_boundaryIdeal_eq_exp_neg_one hin, pow_one]
    exact ⟨hb.1.le, hb.2.le⟩
  obtain ⟨ht, hG, -⟩ := (hGC A₀ Ac ic ι μ (fun _ => 1) hin.cube).2 η ζ _ hin.mem.1 hr' hζ
  exact ⟨ht, hG hin.isG⟩

theorem not_isUnitIn_T_of_isCube (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) (hC : OrderCalculus k) (hUM : UnitRadiusInvariantUnderUnitBall k) (hGC : GaussPointsOfCubes k)
    (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) (hns : ∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ)
    {r : ι → ℝ} (hr : r ∈ Q) {ζ : Ac.Point} (hζ : IsGaussExtension ic μ r η ζ)
    {A₁ : LocalizedFrame k} {κ : Type} [Fintype κ] {i₁ : A₀.K →ₐ[k] A₁.K} {v : κ → A₁.K} {N : κ → ℕ}
    (hcube : IsCube A₀ A₁ i₁ v N) {η₁ : A₁.Point} (hr₁ : IsRestriction i₁ η₁ η) {R : Subalgebra k A₁.K}
    (hcR : η₁.HasCenterOn R) {m' : PresentationFamily A₁.F.X} (hm' : m' ∈ A₁.c.M) {q : LocalPresentation k A₁.K} (hq : q ∈ m'.presentationsAt R) :
    ¬ IsUnitIn R q.T := by
  intro hu
  obtain ⟨i', rfl, R₀', hR₀', hdR⟩ := hq
  have hR₀'X : R₀' ∈ A₁.space := (m'.chart i').2.1 hR₀'
  have hc₀' : η₁.HasCenterOn R₀' := hasCenter_of_dominates hcR hdR
  obtain ⟨m, hm, hlift⟩ := exists_mem_of_forall₂_of_mem_right hcube.lifts hm'
  obtain ⟨p, hp, hind⟩ := (hlift R₀' hR₀'X).1 _ ⟨i', rfl, R₀', hR₀', dominates_refl _⟩
  have hT : (m'.p i').T = i₁ p.T := T_eq_apply_T_of_ind hind
  have hv1 : η.v p.T = 1 := by
    rw [hr₁.2, ← hT]; exact toFun_eq_one_of_isUnitIn hcR hu
  obtain ⟨i₀, rfl, S₀, hS₀, hdS₀⟩ := hp
  have hS₀X : S₀ ∈ A₀.space := (m.chart i₀).2.1 hS₀
  have hcS₀ : η.HasCenterOn S₀ := hasCenter_of_dominates (hasCenter_comap i₁ hr₁ hc₀') hdS₀
  obtain ⟨hζt, hζG⟩ := isGaussExtension_mem_tube_isGaussPoint hGC hin hr hζ
  obtain ⟨Rc, hRc, -⟩ := hC.cn.ex (F := Ac.F) hin.stΞ.1 hζt
  obtain ⟨Rc₀, hRc₀, hdc⟩ := exists_dominates_of_mem_normalizedBlowup hRc.1
  have hcc₀ : ζ.HasCenterOn Rc₀ := hasCenter_of_dominates hRc.2 hdc
  obtain ⟨R₃, hR₃, -, hd₃, hc₃, -⟩ := exists_hasCenter_under_of_isCube hL hQ hin.cube hζ.1 hRc₀ hcc₀
  have e := hL.valuation_point.cen_uniq A₀.F.var hR₃ hS₀X hc₃ hcS₀
  subst e
  obtain ⟨m'', hm'', hlift'⟩ := exists_mem_of_forall₂_of_mem_left hin.cube.lifts hm
  obtain ⟨p'', hp'', hind''⟩ := (hlift' Rc₀ hRc₀).2 _ ⟨i₀, rfl, R₃, hS₀, hd₃⟩
  have hT'' : p''.T = ic (m.p i₀).T := T_eq_apply_T_of_ind hind''
  obtain ⟨i'', rfl, R'', hR'', hd''⟩ := hp''
  have hp''c : m''.p i'' ∈ m''.presentationsAt Rc := ⟨i'', rfl, R'', hR'', dominates_trans hdc hd''⟩
  have hTc : (m''.p i'').T ∈ Rc := T_mem_of_mem_at m'' hp''c
  have hv : ζ.v (m''.p i'').T = 1 := by rw [hT'', ← hζ.1.2]; exact hv1
  exact hns r hr ζ hζ (hUM Ac Ξ ζ Rc hin.stΞ hζG hRc ⟨m'', hm'', _, hp''c, isUnitIn_of_toFun_eq_one hRc.2 hTc hv⟩)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
