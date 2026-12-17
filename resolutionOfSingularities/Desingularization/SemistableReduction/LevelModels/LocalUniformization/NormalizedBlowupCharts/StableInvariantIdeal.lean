import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.RestrictionMapEquiv
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem eq_of_isRestriction {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {w' : GlobalPrincipalization.SeminormPoint vk K'} {w₁ w₂ : GlobalPrincipalization.SeminormPoint vk K} (h1 : IsRestriction i w' w₁) (h2 : IsRestriction i w' w₂) : w₁ = w₂ :=
  seminormPoint_ext (h1.1.trans h2.1.symm) (funext fun f => (h1.2 f).trans (h2.2 f).symm)

theorem exists_isStableIdeal_isInvariantUnderUnitBalls (hFL : CubeTowers.CubeFamilyProperties vk) (hG : GaussExtensionProperties vk) (hGC : GaussPointsOfCubes vk) (hCubeUniqueUpToRelabelling : CubeUniqueUpToRelabelling vk)
    {A₀ Ac : LocalizedFrame vk} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf vk Ac.K}
    {J₀ : IdealSheaf vk A₀.K} {Q : Set (ι → ℝ)} (hin : GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q) {r₀ : ι → ℝ} (hr₀ : r₀ ∈ Q)
    {ζ₀ : Ac.Point} (h₀ : IsGaussExtension ic μ r₀ η ζ₀) (hSA : IsInvariantUnderUnitBalls Ac Ξ ζ₀)
    {AU B : LocalizedFrame vk} {iU : A₀.K →ₐ[k] AU.K} {u : ι → AU.K} {jc : Ac.K →ₐ[k] B.K} {jU : AU.K →ₐ[k] B.K}
    (hsq : CubeSquare A₀ Ac AU B ic μ iU u (fun _ => 1) jc jU) :
    ∃ W₀, B.IsStableIdeal W₀ ∧ ∀ r : ι → ℝ, (∀ b, Real.exp (-1) < r b ∧ r b < 1) → ∀ ζ,
      IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r r₀) η ζ →
      ζ ∈ B.F.tube B.variety ∧ IsInvariantUnderUnitBalls B W₀ ζ := by
  obtain ⟨κ, hκi, hκv, hs⟩ := hCubeUniqueUpToRelabelling A₀ Ac ic ι μ (fun _ => 1) hin.cube AU iU ι u (Equiv.refl ι) hsq.cU
  obtain ⟨s', hs'St, hsee⟩ := hs Ξ hin.stΞ
  set η' := mapEquiv κ ζ₀ with hη'
  have hSA' : IsInvariantUnderUnitBalls AU s' η' := hsee ζ₀ η' (isRestriction_mapEquiv κ ζ₀) hSA
  have hκc : (κ : Ac.K →ₐ[k] AU.K).comp ic = iU := AlgHom.ext fun f => hκi f
  have hκu : (fun a => κ (μ a)) = u := funext fun a => hκv a
  have hg' : IsGaussExtension iU u r₀ η η' := by
    have := isGaussExtension_mapEquiv κ h₀; rw [hκc, hκu] at this; exact this
  have hL := hin.mem
  have hηt : η ∈ A₀.F.tube A₀.variety := hL.1
  have hπη : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hL.2
  have hc1 := hGC A₀ AU iU ι u (fun _ => 1) hsq.cU
  have hη't : η' ∈ AU.F.tube AU.variety := (hc1.2 η η' r₀ hηt (fun a => by
    rw [pow_one, hπη]; exact ⟨(hin.rng r₀ hr₀ a).1.le, (hin.rng r₀ hr₀ a).2.le⟩) hg').1
  have hπη' : AU.idealNorm AU.F.π η' = Real.exp (-1) := by
    obtain ⟨w, -, hw, hwπ, -⟩ := (hFL.cube_properties A₀ AU iU ι u (fun _ => 1) hsq.cU).2.2.2.2.2.2.1 η' hη't
    rw [hwπ, eq_of_isRestriction hw hg'.1, hπη]
  have hcB := hGC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU
  refine ⟨pullbackIdeal jU AU.variety s', (hFL.cube_properties AU B jU ι _ _ hsq.BU).2.2.2.1 s' hs'St, fun r hr ζ hζ => ?_⟩
  have hjj : jc.comp ic = jU.comp iU := AlgHom.ext fun f => (hsq.comm f).symm
  rw [hjj] at hζ
  have htr := (hG.trans (i := iU) (i' := jU) (v := u) (v' := fun b => jc (μ b))
    (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r r₀) (Equiv.sumComm ι ι)
    (η := η) (η' := η') (η'' := ζ) ⟨hsq.cU.indep, hsq.cU.gen⟩ ⟨hsq.BU.indep, hsq.BU.gen⟩
    (fun a => rfl) (fun a => rfl) (fun a => by
      rcases a with a | a
      · exact lt_trans (Real.exp_pos _) (hr a).1
      · exact lt_trans (Real.exp_pos _) (hin.rng r₀ hr₀ a).1)).2 hg'
  have hζ' : IsGaussExtension jU (fun b => jc (μ b)) r η' ζ := htr.mpr hζ
  have := hcB.2 η' ζ r hη't (fun b => by rw [pow_one, hπη']; exact ⟨(hr b).1.le, (hr b).2.le⟩) hζ'
  exact ⟨this.1, this.2.2 s' hs'St.1 hSA'⟩

theorem isPoint_of_mem_of_isSeparatedVariety {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K}
    (hR : R ∈ W) : IsPoint R := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

theorem hasLogCoordinatesAtCenter_pullbackIdeal (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hG : GaussExtensionProperties vk)
    {A₀ Ac : LocalizedFrame vk} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf vk Ac.K}
    {J₀ : IdealSheaf vk A₀.K} {Q : Set (ι → ℝ)} (hin : GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q) {r₀ : ι → ℝ} (hr₀ : r₀ ∈ Q)
    {AU B : LocalizedFrame vk} {iU : A₀.K →ₐ[k] AU.K} {u : ι → AU.K} {jc : Ac.K →ₐ[k] B.K} {jU : AU.K →ₐ[k] B.K}
    (hsq : CubeSquare A₀ Ac AU B ic μ iU u (fun _ => 1) jc jU) {r : ι → ℝ} (hr : r ∈ Q) {ζ : B.Point}
    (hζt : ζ ∈ B.F.tube B.variety)
    (hζ : IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r r₀) η ζ) :
    HasLogCoordinatesAtCenter B.F (pullbackIdeal jc Ac.variety Ξ) ζ := by
  have hfr : IsFractionSubalgebra η.R := (hL.base.pt (isPoint_of_mem_of_isSeparatedVariety A₀.F.var hin.mem.1.1)).2.2.1
  obtain ⟨ζc, hζc, -⟩ := hG.ex ic μ r η ⟨hin.cube.indep, hin.cube.gen⟩ hfr
    (fun b => lt_trans (Real.exp_pos _) (hin.rng r hr b).1)
  have htr := (hG.trans (i := ic) (i' := jc) (v := μ) (v' := fun a => jU (u a))
    (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r r₀) (Equiv.refl (ι ⊕ ι))
    (η := η) (η' := ζc) (η'' := ζ) ⟨hin.cube.indep, hin.cube.gen⟩ ⟨hsq.Bc.indep, hsq.Bc.gen⟩
    (fun a => rfl) (fun a => rfl) (fun a => by
      rcases a with a | a
      · exact lt_trans (Real.exp_pos _) (hin.rng r hr a).1
      · exact lt_trans (Real.exp_pos _) (hin.rng r₀ hr₀ a).1)).2 hζc
  have hζ' := htr.mpr hζ
  exact (hFL.cubeGood Ac B jc ι (fun a => jU (u a)) (fun _ => 1) hsq.Bc Ξ hin.stΞ.1 ζ hζt ζc hζ'.1
    (hin.good r hr ζc hζc)).1

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint
