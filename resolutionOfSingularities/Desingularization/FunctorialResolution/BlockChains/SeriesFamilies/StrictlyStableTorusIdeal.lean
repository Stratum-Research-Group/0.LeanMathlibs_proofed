import Desingularization.SemistableReduction.SeriesFamilies.StrictlyStableTorusIdeal
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.TorificIdealSheaf
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.TorificIdeal
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.torusIdealStrictlyStableOnWall (hMu : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsMuPowerGrading k) (hGL : MuInvariantChartDescends k) (hWO : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIsInvariantOpen k) (hWP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIdealsPrincipal k)
    (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hStab : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hK : CoeffPreservationProperties k) (hTor : HasTorusPresentations k)
    (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hGrad : GradingProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hNormalizedBlowupChartDescription : NormalizedBlowupChartDescription k)
    (hS : CoeffSpanProperties k) (hIcl : IntegralClosureProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorusIdealStrictlyStableOnWall k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  have hWOab := hWO A B i μ N M a b Ξ hc hM ha hb hΞ
  have hWW : Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) := ⟨subset_refl _, hWOab.1.2⟩
  have hOver : LiesOver (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) B.space := fun R' h => liesOver_normalizedBlowup hB _ _ R' h.1
  have hIT := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isIdealSheaf_torificIdeal_on_wall hB hCoherentIdealProperties hGrad hCF hMu hGL hWO hWP hc hM ha hb hΞ
  have hPΞ := hCoherentIdealProperties.pull_idl (J := Ξ) B.F.var hWW hOver hΞ.1.1
  have hIM : Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) (mulIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M)) :=
    (hCoherentIdealProperties.ops hPΞ.1 hIT).1
  obtain ⟨-, -, -, -, -, hv, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have hprI := (hv ()).1
  have hcosμ : Desingularization.LogRegularModels.IsCosupportedIn B.space (principalIdeal μ) B.F.π := fun R hR x hx => by
    obtain ⟨hxR, n, hn⟩ := ((hv ()).2 R hR).2.2 hx
    exact ⟨hxR, n, Submodule.subset_span hn⟩
  have hPμ := hCoherentIdealProperties.pull_idl (J := principalIdeal μ) B.F.var hWW hOver hprI.1.1
  have hTorificCosupported : Desingularization.LogRegularModels.IsCosupportedIn (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) (torificIdeal i μ M) B.uniformizerIdeal := by
    intro R' hR' x hx
    obtain ⟨R0, hR0, hd, hl, hμR, hμ0⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.exists_dominates_mu_mem_of_mem_wall hB hCF hc hR'
    obtain ⟨hxR, n, hn⟩ := hPμ.2.1 B.F.π hcosμ R' hR' hx
    refine mem_rad_torificIdeal_of_pow_mem hμR hxR (n := n) ?_
    have hsub : Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.pullback B.space (principalIdeal μ) R') ⊆ Desingularization.LogRegularModels.spanIn R' {μ} := by
      show ((Submodule.span R' _ : Submodule R' B.K) : Set B.K) ⊆
        ((Submodule.span R' _ : Submodule R' B.K) : Set B.K)
      rw [SetLike.coe_subset_coe]
      refine Submodule.span_le.mpr ?_
      show ((Submodule.span R' _ : Submodule R' B.K) : Set B.K) ⊆
        ((Submodule.span R' _ : Submodule R' B.K) : Set B.K)
      rw [SetLike.coe_subset_coe]
      refine Submodule.span_le.mpr ?_
      rintro f ⟨R, -, hdom, hf⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hf
      exact Submodule.mem_span_singleton.mpr ⟨⟨r, hdom.1 r.2⟩, rfl⟩
    exact hsub hn
  have hcosΞ : Desingularization.LogRegularModels.IsCosupportedIn B.space Ξ B.F.π := fun R hR x hx =>
    hΞ.1.2.2 R hR (Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_refl _⟩, hx⟩)
  have hCΞ := hPΞ.2.1 B.F.π hcosΞ
  have hCM := (hCoherentIdealProperties.ops_cos hWW hPΞ.1 hIT hCΞ).1 hTorificCosupported
  exact ⟨⟨hIT, fun R' hR' p hp => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.preservesCoeffs_torificIdeal_of_mem_wall hK hS hB hCF hChF hc hΞ hR' hp⟩,
    ⟨hIM, fun R' hR' p hp =>
      _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.preservesCoeffs_mulIdeal_pull_torificIdeal hK hS hB hV hNormalizedBlowupChartDescription hCoherentIdealProperties hIcl hStab hTor hCF hChF hc hΞ hR' hp⟩,
    hTorificCosupported, hCM⟩
end Desingularization.SemistableReduction.BallFamilies
