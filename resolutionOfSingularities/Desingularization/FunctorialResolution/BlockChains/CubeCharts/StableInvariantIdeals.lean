import Desingularization.SemistableReduction.CubeCharts.StableInvariantIdeals
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.InvariantUnderUnitBall
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.exists_isStable_isInvariantUnderUnitBall (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hG : GaussExtensionProperties k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hCubeRelabelling : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeRelabelling k)
    {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K}
    {J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K} {Q : Set (ι → ℝ)} (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) {r₀ : ι → ℝ} (hr₀ : r₀ ∈ Q)
    {ζ₀ : Ac.Point} (h₀ : IsGaussExtension ic μ r₀ η ζ₀) (hSA : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall Ac Ξ ζ₀)
    {AU B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {iU : A₀.K →ₐ[k] AU.K} {u : ι → AU.K} {jc : Ac.K →ₐ[k] B.K} {jU : AU.K →ₐ[k] B.K}
    (hsq : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeSquare A₀ Ac AU B ic μ iU u (fun _ => 1) jc jU) :
    ∃ W₀, B.IsStable W₀ ∧ ∀ r : ι → ℝ, (∀ b, Real.exp (-1) < r b ∧ r b < 1) → ∀ ζ,
      IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r r₀) η ζ →
      ζ ∈ B.F.tube B.space ∧ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall B W₀ ζ := by
  obtain ⟨κ, hκi, hκv, hs⟩ := hCubeRelabelling A₀ Ac ic ι μ (fun _ => 1) hin.cube AU iU ι u (Equiv.refl ι) hsq.cU
  obtain ⟨s', hs'St, hsee⟩ := hs Ξ hin.stΞ
  set η' := pointMapEquiv κ ζ₀ with hη'
  have hSA' : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall AU s' η' := hsee ζ₀ η' (isRestriction_pointMapEquiv κ ζ₀) hSA
  have hκc : (κ : Ac.K →ₐ[k] AU.K).comp ic = iU := AlgHom.ext fun f => hκi f
  have hκu : (fun a => κ (μ a)) = u := funext fun a => hκv a
  have hg' : IsGaussExtension iU u r₀ η η' := by
    have := isGaussExtension_map κ h₀; rw [hκc, hκu] at this; exact this
  have hL := hin.mem
  have hηt : η ∈ A₀.F.tube A₀.space := hL.1
  have hπη : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hL.2
  have hc1 := hGC A₀ AU iU ι u (fun _ => 1) hsq.cU
  have hη't : η' ∈ AU.F.tube AU.space := (hc1.2 η η' r₀ hηt (fun a => by
    rw [pow_one, hπη]; exact ⟨(hin.rng r₀ hr₀ a).1.le, (hin.rng r₀ hr₀ a).2.le⟩) hg').1
  have hπη' : AU.idealNorm AU.F.π η' = Real.exp (-1) := by
    obtain ⟨w, -, hw, hwπ, -⟩ := (hFL.cubeProperties A₀ AU iU ι u (fun _ => 1) hsq.cU).2.2.2.2.2.2.1 η' hη't
    rw [hwπ, eq_of_isRestriction hw hg'.1, hπη]
  have hcB := hGC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU
  refine ⟨pullAlong jU AU.space s', (hFL.cubeProperties AU B jU ι _ _ hsq.BU).2.2.2.1 s' hs'St, fun r hr ζ hζ => ?_⟩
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

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall.isGoodAtCenter_pullAlong_of_isGaussExtension (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hG : GaussExtensionProperties k)
    {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K}
    {J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K} {Q : Set (ι → ℝ)} (hin : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q) {r₀ : ι → ℝ} (hr₀ : r₀ ∈ Q)
    {AU B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {iU : A₀.K →ₐ[k] AU.K} {u : ι → AU.K} {jc : Ac.K →ₐ[k] B.K} {jU : AU.K →ₐ[k] B.K}
    (hsq : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeSquare A₀ Ac AU B ic μ iU u (fun _ => 1) jc jU) {r : ι → ℝ} (hr : r ∈ Q) {ζ : B.Point}
    (hζt : ζ ∈ B.F.tube B.space)
    (hζ : IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r r₀) η ζ) :
    IsLogRegularAtCenterOnBlowup B.F (pullAlong jc Ac.space Ξ) ζ := by
  have hfr : SpansFractionField η.R := (hL.base.pt (isPoint_of_mem A₀.F.var hin.mem.1.1)).2.2.1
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

end Desingularization.SemistableReduction.CubeTranslations.CubeConclusionOfInvariantUnderUnitBall
