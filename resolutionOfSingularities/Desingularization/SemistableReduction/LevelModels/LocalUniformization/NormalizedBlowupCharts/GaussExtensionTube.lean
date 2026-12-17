import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.CenterLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A₀ Ac : LocalizedFrame vk} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : IdealSheaf vk Ac.K} {J₀ : IdealSheaf vk A₀.K} {Q : Set (ι → ℝ)}

theorem T_eq_map_T_of_induced {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι' : Type} {i : K →ₐ[k] K'}
    {v : ι' → K'} {p : LocalPresentation vk K} {p' : LocalPresentation vk K'} (h : ExtendsPresentationFixingVars i v p p') : p'.T = i p.T := by
  obtain ⟨-, -, ⟨_, e⟩, -⟩ := h.1
  exact e

theorem gaussExtension_mem_tube_and_isGaussPoint (hGC : GaussPointsOfCubes vk) (hin : GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q) {r : ι → ℝ} (hr : r ∈ Q) {ζ : Ac.Point}
    (hζ : IsGaussExtension ic μ r η ζ) : ζ ∈ Ac.F.tube Ac.variety ∧ IsGaussPoint Ac ζ := by
  have hr' : ∀ b : ι, A₀.idealNorm A₀.F.π η ^ (fun _ => 1) b ≤ r b ∧ r b ≤ 1 := by
    intro b
    have := hin.rng r hr b
    rw [idealNorm_boundaryIdeal_eq_exp_neg_one hin, pow_one]
    exact ⟨this.1.le, this.2.le⟩
  obtain ⟨ht, hG, -⟩ := (hGC A₀ Ac ic ι μ (fun _ => 1) hin.cube).2 η ζ _ hin.mem.1 hr' hζ
  exact ⟨ht, hG hin.isG⟩

theorem not_isUnitIn_radius_of_isCube (hL : AlgebraicLemmas vk) (hQ : CubePointLiesOverUniquePoint vk) (hC : LogTaylorCalculus vk) (hUM : GaussPointInvariantOfUnitRadius vk) (hGC : GaussPointsOfCubes vk)
    (hin : GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q) (hns : ∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBalls Ac Ξ ζ)
    {r : ι → ℝ} (hr : r ∈ Q) {ζ : Ac.Point} (hζ : IsGaussExtension ic μ r η ζ)
    {A₁ : LocalizedFrame vk} {κ : Type} [Fintype κ] {i₁ : A₀.K →ₐ[k] A₁.K} {v : κ → A₁.K} {N : κ → ℕ}
    (hcube : IsCube A₀ A₁ i₁ v N) {η₁ : A₁.Point} (hr₁ : IsRestriction i₁ η₁ η) {R : Subalgebra vk.integer A₁.K}
    (hcR : η₁.HasCenter R) {m' : PresentationFamily A₁.F.X} (hm' : m' ∈ A₁.c.M) {q : LocalPresentation vk A₁.K} (hq : q ∈ m'.presentationsAt R) :
    ¬ IsUnitIn R q.T := by
  intro hu
  obtain ⟨i', rfl, R₀', hR₀', hdR⟩ := hq
  have hR₀'X : R₀' ∈ A₁.variety := (m'.chart i').2.1 hR₀'
  have hc₀' : η₁.HasCenter R₀' := hasCenter_of_dominates hcR hdR
  obtain ⟨m, hm, hlift⟩ := forall₂_exists_of_mem_right hcube.lifts hm'
  obtain ⟨p, hp, hind⟩ := (hlift R₀' hR₀'X).1 _ ⟨i', rfl, R₀', hR₀', dominates_refl _⟩
  have hT : (m'.p i').T = i₁ p.T := T_eq_map_T_of_induced hind
  have hv1 : η.v p.T = 1 := by
    rw [hr₁.2, ← hT]; exact toFun_eq_one_of_isUnitIn hcR hu
  obtain ⟨i₀, rfl, S₀, hS₀, hdS₀⟩ := hp
  have hS₀X : S₀ ∈ A₀.variety := (m.chart i₀).2.1 hS₀
  have hcS₀ : η.HasCenter S₀ := hasCenter_of_dominates (hasCenter_comap_of_isRestriction i₁ hr₁ hc₀') hdS₀
  obtain ⟨hζt, hζG⟩ := gaussExtension_mem_tube_and_isGaussPoint hGC hin hr hζ
  obtain ⟨Rc, hRc, -⟩ := hC.cn.ex (F := Ac.F) hin.stΞ.1 hζt
  obtain ⟨Rc₀, hRc₀, hdc⟩ := exists_dominated_of_mem_normalizedBlowup hRc.1
  have hcc₀ : ζ.HasCenter Rc₀ := hasCenter_of_dominates hRc.2 hdc
  obtain ⟨R₃, hR₃, -, hd₃, hc₃, -⟩ := exists_center_under_cube_point hL hQ hin.cube hζ.1 hRc₀ hcc₀
  have e := hL.valuation_point.cen_uniq A₀.F.var hR₃ hS₀X hc₃ hcS₀
  subst e
  obtain ⟨m'', hm'', hlift'⟩ := forall₂_exists_of_mem_left hin.cube.lifts hm
  obtain ⟨p'', hp'', hind''⟩ := (hlift' Rc₀ hRc₀).2 _ ⟨i₀, rfl, R₃, hS₀, hd₃⟩
  have hT'' : p''.T = ic (m.p i₀).T := T_eq_map_T_of_induced hind''
  obtain ⟨i'', rfl, R'', hR'', hd''⟩ := hp''
  have hp''c : m''.p i'' ∈ m''.presentationsAt Rc := ⟨i'', rfl, R'', hR'', dominates_trans hdc hd''⟩
  have hTc : (m''.p i'').T ∈ Rc := T_mem_of_mem_at m'' hp''c
  have hv : ζ.v (m''.p i'').T = 1 := by rw [hT'', ← hζ.1.2]; exact hv1
  exact hns r hr ζ hζ (hUM Ac Ξ ζ Rc hin.stΞ hζG hRc ⟨m'', hm'', _, hp''c, isUnitIn_of_toFun_eq_one hRc.2 hTc hv⟩)
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
