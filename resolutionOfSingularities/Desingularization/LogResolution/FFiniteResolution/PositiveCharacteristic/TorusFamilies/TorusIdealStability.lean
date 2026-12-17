import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorificIdealCoherence
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem torusIdealStableOnWall (hMu : WeightGradingExists k) (hGL : InvariantChartDescends k) (hWO : WallIsOpenInvariant k) (hWP : WallIdealsPrincipal k)
    (hCF : CubeProperties k) (hChF : ChainProperties k) (hStab : StabilityProperties k) (hK : PreservationProperties k) (hTor : TorusPresentationProperties k)
    (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hGrad : GradedSubalgebraProperties k) (hIdealSheaf : IdealSheafProperties k) (hNormalizedBlowup : NormalizedBlowupProperties k)
    (hS : PowerSeriesMapProperties k) (hIcl : IntegralClosureProperties k) : TorusIdealStableOnWall k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  have hWOab := hWO A B i μ N M a b Ξ hc hM ha hb hΞ
  have hWW : IsOpenIn (wall A B i μ M a b Ξ) (wall A B i μ M a b Ξ) := ⟨subset_refl _, hWOab.1.2⟩
  have hOver : LiesOver (wall A B i μ M a b Ξ) B.space := fun R' h => liesOver_normalizedBlowup hB _ _ R' h.1
  have hIT := isCoherentIdeal_torificIdeal_wall hB hIdealSheaf hGrad hCF hMu hGL hWO hWP hc hM ha hb hΞ
  have hPΞ := hIdealSheaf.pull_idl (J := Ξ) B.F.var hWW hOver hΞ.1.1
  have hIM : IsCoherentIdeal (wall A B i μ M a b Ξ) (mulIdeal (pullback B.space Ξ) (torificIdeal i μ M)) :=
    (hIdealSheaf.ops hPΞ.1 hIT).1
  obtain ⟨-, -, -, -, -, hv, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have hprI := (hv ()).1
  have hcosμ : IsCosupportedIn B.space (principalIdeal μ) B.F.π := fun R hR x hx => by
    obtain ⟨hxR, n, hn⟩ := ((hv ()).2 R hR).2.2 hx
    exact ⟨hxR, n, Submodule.subset_span hn⟩
  have hPμ := hIdealSheaf.pull_idl (J := principalIdeal μ) B.F.var hWW hOver hprI.1.1
  have hTorificCosupported : IsCosupportedIn (wall A B i μ M a b Ξ) (torificIdeal i μ M) B.boundaryIdeal := by
    intro R' hR' x hx
    obtain ⟨R0, hR0, hd, hl, hμR, hμ0⟩ := exists_dominates_of_mem_wall hB hCF hc hR'
    obtain ⟨hxR, n, hn⟩ := hPμ.2.1 B.F.π hcosμ R' hR' hx
    refine mem_radicalIn_torificIdeal_of_pow_mem hμR hxR (n := n) ?_
    have hsub : spanIn R' (pullback B.space (principalIdeal μ) R') ⊆ spanIn R' {μ} := by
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
  have hcosΞ : IsCosupportedIn B.space Ξ B.F.π := fun R hR x hx =>
    hΞ.1.2.2 R hR (Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_refl _⟩, hx⟩)
  have hCΞ := hPΞ.2.1 B.F.π hcosΞ
  have hCM := (hIdealSheaf.ops_cos hWW hPΞ.1 hIT hCΞ).1 hTorificCosupported
  exact ⟨⟨hIT, fun R' hR' p hp => preserves_torificIdeal_of_mem_wall hK hS hB hCF hChF hc hΞ hR' hp⟩,
    ⟨hIM, fun R' hR' p hp =>
      preserves_mulIdeal_pullback_torificIdeal hK hS hB hV hNormalizedBlowup hIdealSheaf hIcl hStab hTor hCF hChF hc hΞ hR' hp⟩,
    hTorificCosupported, hCM⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
