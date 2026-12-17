import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DifferentialIdealGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsDiffIdealOfStrictlyStable_of_gaussNorm (hBase : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hI : IdealSheafProperties vk) (hM : ModelProperties vk) (hPt : ValuationPointProperties vk)
    (hK : CoeffPreservationProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hB : BallPresentationProperties vk) (hST : LogSubmersiveTaylorSubstitution vk) (hGC : LogCharts.LogChartNearGoodPoint vk)
    (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique vk) (hCG : LogCharts.PointsOfLogChartGood vk) (hTP : LogCharts.TaylorMapExistsUnique vk) (hTC : LogCharts.TaylorMapsDifferByReparam vk)
    (hChF : ChainProperties vk) (hStab : StabilityProperties vk) (hGa : GaussNormProperties vk) (hGO : GlobalPrincipalization.GoodLocusIsOpen vk) (hEU : StrictlyStableIdealExtends vk) :
    ExistsDiffIdealOfStrictlyStable vk := by
  intro A s J n hs hJ hSJ
  have hXvar : IsSeparatedVariety A.F.X := A.F.var
  have hMX : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hMW : A.F.IsAdmissibleBlowup (normalizedBlowup A.F.X s) := hM.isModel_normalizedBlowup hMX hs.1
  obtain ⟨hWvar, hWinv, hWmod, hWπ, -, -⟩ := hM.var hMW
  have open_self : ∀ {W : ModelSpace vk A.K}, IsSeparatedVariety W → IsOpenSubspace W W :=
    fun hW => ⟨subset_rfl, fun R hR => hVar.pt hW hR⟩
  have hXX := open_self hXvar
  have hWW := open_self hWvar
  set W := normalizedBlowup A.F.X s with hWdef
  set Gs : ModelSpace vk A.K := {R ∈ W | HasLogCoordinates (pullback A.F.X A.F.π) R} with hGsdef
  obtain ⟨hGW, -, -⟩ := hGO A.K A.j A.F W hMW
  by_cases hne : Gs.Nonempty
  swap
  · refine ⟨s, 0, hs, fun w _ hGd => ?_⟩
    obtain ⟨R, ⟨hRW, -⟩, hgood⟩ := hGd
    exact absurd ⟨R, hRW, hgood⟩ hne
  have hGvar : IsSeparatedVariety Gs := hVar.openVar A.K Gs W hWvar hGW hne
  have hGG : IsOpenSubspace Gs Gs := ⟨subset_rfl, hGW.2⟩
  have hWX := hWmod.1
  obtain ⟨hJW, hJcos, -⟩ := hI.pull_idl (W' := W) hXvar hWW hWX hJ.1.1
  have hπW : IsCoherentIdealSheaf W (pullback A.F.X A.F.π) := hWπ.1
  have hpt : ∀ R ∈ W, IsPoint R := fun R hR => by
    obtain ⟨B, hB, hRB, -⟩ := hVar.pt hWvar hR; exact ⟨B, hB, hRB⟩
  have hπR : ∀ R ∈ W, pullback A.F.X A.F.π R ⊆ R ∧ ∃ f ∈ pullback A.F.X A.F.π R, f ≠ 0 := by
    intro R hR
    obtain ⟨h1, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hWW hπW hR
    exact ⟨h1, f, by rw [hT]; exact mem_span_of_mem hfT, hf0⟩
  have hJR : ∀ R ∈ W, pullback A.F.X J R ⊆ R := fun R hR => (hI.at_pt hWW hJW hR).1
  set D := taylorCoeffIdeal (pullback A.F.X A.F.π) (pullback A.F.X J) n with hD
  have hDidl : IsCoherentIdealSheaf Gs D := isCoherentIdealSheaf_diffIdeal hB hK hBase hPowerSeriesExtension hGC hLogChartTaylorExistsUnique hCG hTP hTC hI n hGW hπW hJW
    (fun R hR => ⟨(hπR R hR.1).1, hR.2⟩)
  have hInvs : IsStable A.c A.F.X s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hEqvW : IsEquivariant A.c W := (hChF.isEquivariant_and_isEquivariant_blowup A.c hXvar A.F.inv hInvs).2
  have hSJW : IsStrictlyStable A.c W (pullback A.F.X J) := (hStab.pullI A.c hXvar A.F.inv hWvar hWinv hWX hEqvW).2 hSJ
  have hkeep : ∀ R ∈ Gs, ∀ p, IsMember A.c R p → MapsCoeffsInto p.τ (D R) := by
    intro R hR p hp
    have hpR := hEqvW R hR.1 p hp
    have hrad := (hChF.mono_eqv A.c hMX hXX A.F.inv R (hpt R hR.1) (hWX R hR.1) p hp hpR).1
    exact preservesCoeffs_span_taylorCoeffs hST hK (hpt R hR.1) (hπR R hR.1).1 (hπR R hR.1).2 p hpR (hSJW.2 R hR.1 p hp) hrad
  have hSInv : IsStrictlyStable A.c Gs D := ⟨hDidl, hkeep⟩
  have hcos : IsCosupportedIn Gs D A.boundaryIdeal := by
    intro R hR f hf
    have hπeq : pullback A.F.X (pullback A.F.X A.F.π) R = pullback A.F.X A.F.π R :=
      hI.pull_pull hXvar hXvar (fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩) (hBase.pt (hpt R hR.1)).1 (hWX R hR.1)
    have h1 := hJcos _ hJ.1.2.2 R hR.1 (by rw [hπeq]; exact hf)
    obtain ⟨C⟩ := hR.2
    obtain ⟨τ, hm, ht, -⟩ := (hTP A.K (pullback A.F.X A.F.π) R (hpt R hR.1) C).1 1
    have hsub : pullback A.F.X J R ⊆ D R := fun g hg =>
      mem_span_of_mem ⟨C, τ, hm, ht, g, hg, 0, by simp, by rw [coeff_zero_eq_constantCoeff_apply, hm]⟩
    exact ⟨h1.1, h1.2.imp fun m hm' => span_subset_of_subset_span (fun x hx => mem_span_of_mem (hsub hx)) hm'⟩
  obtain ⟨I, d, hIst, -, hIeq⟩ := hEU A s Gs D hs hGW hne hSInv hcos
  refine ⟨I, d, hIst, fun w hw hGd => ?_⟩
  obtain ⟨R, ⟨hRW, hcen⟩, hgood⟩ := hGd
  have hRG : R ∈ Gs := ⟨hRW, hgood⟩
  have hce : ∃ R' ∈ Gs, w.HasCenter R' := ⟨R, hRG, hcen⟩
  obtain ⟨hsG, -, -⟩ := hI.pull_idl (W' := Gs) hXvar hGG (fun R hR => hWX R hR.1) hs.1.1
  have hpowG : IsCoherentIdealSheaf Gs (idealPow (pullback A.F.X s) d) := (hI.ops hsG hsG).2.2.1 d
  have e1 : A.idealNorm I w = idealNorm Gs (pullback A.F.X I) w :=
    (hPt.norm_pull hXvar hGvar (fun R hR => hWX R hR.1) hIst.1.1 hce).symm
  have e2 : idealNorm Gs (pullback A.F.X I) w = idealNorm Gs (idealMul (idealPow (pullback A.F.X s) d) D) w := by
    unfold idealNorm; congr 1; ext t
    constructor
    · rintro ⟨R', hR', hc', f, hf, rfl⟩; exact ⟨R', hR', hc', f, by rw [← hIeq R' hR']; exact hf, rfl⟩
    · rintro ⟨R', hR', hc', f, hf, rfl⟩; exact ⟨R', hR', hc', f, by rw [hIeq R' hR']; exact hf, rfl⟩
  have e3 := (hPt.norm_ops hGvar hpowG hDidl hce).1
  have e4 := (hPt.norm_ops hGvar hsG hsG hce).2.2.1 d
  have e5 : idealNorm Gs (pullback A.F.X s) w = A.idealNorm s w := hPt.norm_pull hXvar hGvar (fun R hR => hWX R hR.1) hs.1.1 hce
  have e6 : idealNorm Gs D w = maxTaylorCoeffNorm A.F s J n w := by
    rw [hD, gaussNorm_diffIdeal_eq_sSup hTP hGa w R hRG (fun x hx => hx.1) hcen
      (fun R' hR' hc' => hPt.cen_uniq hWvar hR' hRW hc' hcen) (fun R' hR' => hpt R' hR'.1)
      (fun R' hR' => hJR R' hR'.1)]
    rfl
  rw [e1, e2, e3, e4, e5, e6]
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
