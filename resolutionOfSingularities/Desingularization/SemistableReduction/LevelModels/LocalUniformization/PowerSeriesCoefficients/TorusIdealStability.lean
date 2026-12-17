import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoherentTorificIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificIdeals
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem torusIdealStrictlyStableOnWall (hMu : ExistsGradingByPowers vk) (hGL : InvariantChartComapIsChart vk) (hWO : WallIsOpenInvariant vk) (hWP : PullbackPrincipalOnWall vk)
    (hCF : CubeProperties vk) (hChF : ChainProperties vk) (hStab : StabilityProperties vk) (hK : CoeffPreservationProperties vk) (hTor : TorusPresentationProperties vk)
    (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hGrad : GradedSubalgebraProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk)
    (hS : CoeffSpanProperties vk) (hIcl : IntegralClosureOfIdealProperties vk) : TorusIdealStrictlyStableOnWall vk := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  have hWOab := hWO A B i μ N M a b Ξ hc hM ha hb hΞ
  have hWW : IsOpenSubspace (wall A B i μ M a b Ξ) (wall A B i μ M a b Ξ) := ⟨subset_refl _, hWOab.1.2⟩
  have hOver : IsOver (wall A B i μ M a b Ξ) B.variety := fun R' h => isOver_normalizedBlowup hB _ _ R' h.1
  have hIT := isCoherentIdealSheaf_wall_torificIdeal hB hIdealSheafProperties hGrad hCF hMu hGL hWO hWP hc hM ha hb hΞ
  have hPΞ := hIdealSheafProperties.pull_idl (J := Ξ) B.F.var hWW hOver hΞ.1.1
  have hIM : IsCoherentIdealSheaf (wall A B i μ M a b Ξ) (idealMul (pullback B.variety Ξ) (torificIdeal i μ M)) :=
    (hIdealSheafProperties.ops hPΞ.1 hIT).1
  obtain ⟨-, -, -, -, -, hv, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have hprI := (hv ()).1
  have hcosμ : IsCosupportedIn B.variety (principalIdeal μ) B.F.π := fun R hR x hx => by
    obtain ⟨hxR, n, hn⟩ := ((hv ()).2 R hR).2.2 hx
    exact ⟨hxR, n, Submodule.subset_span hn⟩
  have hPμ := hIdealSheafProperties.pull_idl (J := principalIdeal μ) B.F.var hWW hOver hprI.1.1
  have hWallCosupported : IsCosupportedIn (wall A B i μ M a b Ξ) (torificIdeal i μ M) B.boundaryIdeal := by
    intro R' hR' x hx
    obtain ⟨R0, hR0, hd, hl, hμR, hμ0⟩ := exists_dominates_of_mem_wall hB hCF hc hR'
    obtain ⟨hxR, n, hn⟩ := hPμ.2.1 B.F.π hcosμ R' hR' hx
    refine mem_radical_torificIdeal_of_pow_mem_span hμR hxR (n := n) ?_
    have hsub : span R' (pullback B.variety (principalIdeal μ) R') ⊆ span R' {μ} := by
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
  have hcosΞ : IsCosupportedIn B.variety Ξ B.F.π := fun R hR x hx =>
    hΞ.1.2.2 R hR (Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_refl _⟩, hx⟩)
  have hCΞ := hPΞ.2.1 B.F.π hcosΞ
  have hCM := (hIdealSheafProperties.ops_cos hWW hPΞ.1 hIT hCΞ).1 hWallCosupported
  exact ⟨⟨hIT, fun R' hR' p hp => mapsCoeffsInto_torificIdeal_of_mem_wall hK hS hB hCF hChF hc hΞ hR' hp⟩,
    ⟨hIM, fun R' hR' p hp =>
      mapsCoeffsInto_idealMul_pullback_torificIdeal hK hS hB hV hNormalizedBlowupProperties hIdealSheafProperties hIcl hStab hTor hCF hChF hc hΞ hR' hp⟩,
    hWallCosupported, hCM⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
