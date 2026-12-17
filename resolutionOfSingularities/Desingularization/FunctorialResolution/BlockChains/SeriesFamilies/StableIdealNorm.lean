import Desingularization.SemistableReduction.SeriesFamilies.StableIdealNorm
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsStableIdealNormEq_of_extendStrictlyStableIdeal (hBase : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hM : NormalizedBlowupModelProperties k) (hPt : SeminormPointProperties k)
    (hK : CoeffPreservationProperties k) (hDeformationExtension : DeformationExtensionProperties k) (hB : LogChartBallPresentationProperties k) (hST : LogSubmersiveTaylorSubstitution k) (hGC : LogCharts.ExistsLogChartNearPoint k)
    (hLogChartTaylorExistsUnique : LogCharts.LogChartTaylorExistsUnique k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hTC : LogCharts.TaylorMapUniqueUpToReparametrization k)
    (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hStab : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hGa : GaussNormProperties k) (hGO : BallPresentations.GoodLocusIsOpen k) (hEU : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableIdealNormEq k := by
  intro A s J n hs hJ hSJ
  have hXvar : Desingularization.LogRegularModels.IsNormalVariety A.F.X := A.F.var
  have hMX : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hMW : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := hM.isModel_blowup hMX hs.1
  obtain ⟨hWvar, hWinv, hWmod, hWπ, -, -⟩ := hM.var hMW
  have open_self : ∀ {W : Desingularization.LogRegularModels.Model k A.K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsOpenSubspace W W :=
    fun hW => ⟨subset_rfl, fun R hR => hVar.pt hW hR⟩
  have hXX := open_self hXvar
  have hWW := open_self hWvar
  set W := Desingularization.LogRegularModels.normalizedBlowup A.F.X s with hWdef
  set Gs : Desingularization.LogRegularModels.Model k A.K := {R ∈ W | IsLogRegular (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R} with hGsdef
  obtain ⟨hGW, -, -⟩ := hGO A.K A.j A.F W hMW
  by_cases hne : Gs.Nonempty
  swap
  · refine ⟨s, 0, hs, fun w _ hGd => ?_⟩
    obtain ⟨R, ⟨hRW, -⟩, hgood⟩ := hGd
    exact absurd ⟨R, hRW, hgood⟩ hne
  have hGvar : Desingularization.LogRegularModels.IsNormalVariety Gs := hVar.openVar A.K Gs W hWvar hGW hne
  have hGG : Desingularization.LogRegularModels.IsOpenSubspace Gs Gs := ⟨subset_rfl, hGW.2⟩
  have hWX := hWmod.1
  obtain ⟨hJW, hJcos, -⟩ := hI.pull_idl (W' := W) hXvar hWW hWX hJ.1.1
  have hπW : Desingularization.LogRegularModels.IsCoherentIdeal W (Desingularization.LogRegularModels.pullback A.F.X A.F.π) := hWπ.1
  have hpt : ∀ R ∈ W, IsPoint R := fun R hR => by
    obtain ⟨B, hB, hRB, -⟩ := hVar.pt hWvar hR; exact ⟨B, hB, hRB⟩
  have hπR : ∀ R ∈ W, Desingularization.LogRegularModels.pullback A.F.X A.F.π R ⊆ R ∧ ∃ f ∈ Desingularization.LogRegularModels.pullback A.F.X A.F.π R, f ≠ 0 := by
    intro R hR
    obtain ⟨h1, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hWW hπW hR
    exact ⟨h1, f, by rw [hT]; exact mem_spanIn_of_mem hfT, hf0⟩
  have hJR : ∀ R ∈ W, Desingularization.LogRegularModels.pullback A.F.X J R ⊆ R := fun R hR => (hI.at_pt hWW hJW hR).1
  set D := taylorCoeffIdeal (Desingularization.LogRegularModels.pullback A.F.X A.F.π) (Desingularization.LogRegularModels.pullback A.F.X J) n with hD
  have hDidl : Desingularization.LogRegularModels.IsCoherentIdeal Gs D := isIdealSheaf_taylorCoeffIdeal hB hK hBase hDeformationExtension hGC hLogChartTaylorExistsUnique hCG hTP hTC hI n hGW hπW hJW
    (fun R hR => ⟨(hπR R hR.1).1, hR.2⟩)
  have hInvs : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable A.c A.F.X s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hEqvW : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant A.c W := (hChF.eqv_of_inv_blowup A.c hXvar A.F.inv hInvs).2
  have hSJW : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c W (Desingularization.LogRegularModels.pullback A.F.X J) :=
    (hStab.pullI A.c hXvar A.F.inv hWvar hWinv hWX hEqvW).2 hSJ
  have hkeep : ∀ R ∈ Gs, ∀ p, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember A.c R p → PreservesCoeffs p.τ (D R) := by
    intro R hR p hp
    have hpR := hEqvW R hR.1 p hp
    have hrad := (hChF.mono_eqv A.c hMX hXX A.F.inv R (hpt R hR.1) (hWX R hR.1) p hp hpR).1
    exact preservesCoeffs_spanIn_taylorCoeffs hST hK (hpt R hR.1) (hπR R hR.1).1 (hπR R hR.1).2 p hpR
      (hSJW.2 R hR.1 p hp) hrad
  have hSInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c Gs D := ⟨hDidl, hkeep⟩
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn Gs D A.uniformizerIdeal := by
    intro R hR f hf
    have hπeq : Desingularization.LogRegularModels.pullback A.F.X (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R = Desingularization.LogRegularModels.pullback A.F.X A.F.π R :=
      hI.pull_pull hXvar hXvar (fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩)
        (hBase.pt (hpt R hR.1)).1 (hWX R hR.1)
    have h1 := hJcos _ hJ.1.2.2 R hR.1 (by rw [hπeq]; exact hf)
    obtain ⟨C⟩ := hR.2
    obtain ⟨τ, hm, ht, -⟩ := (hTP A.K (Desingularization.LogRegularModels.pullback A.F.X A.F.π) R (hpt R hR.1) C).1 1
    have hsub : Desingularization.LogRegularModels.pullback A.F.X J R ⊆ D R := fun g hg =>
      mem_spanIn_of_mem ⟨C, τ, hm, ht, g, hg, 0, by simp, by rw [coeff_zero_eq_constantCoeff_apply, hm]⟩
    exact ⟨h1.1, h1.2.imp fun m hm' => spanIn_subset_of_subset_spanIn (fun x hx => mem_spanIn_of_mem (hsub hx)) hm'⟩
  obtain ⟨I, d, hIst, -, hIeq⟩ := hEU A s Gs D hs hGW hne hSInv hcos
  refine ⟨I, d, hIst, fun w hw hGd => ?_⟩
  obtain ⟨R, ⟨hRW, hcen⟩, hgood⟩ := hGd
  have hRG : R ∈ Gs := ⟨hRW, hgood⟩
  have hce : ∃ R' ∈ Gs, w.HasCenter R' := ⟨R, hRG, hcen⟩
  obtain ⟨hsG, -, -⟩ := hI.pull_idl (W' := Gs) hXvar hGG (fun R hR => hWX R hR.1) hs.1.1
  have hpowG : Desingularization.LogRegularModels.IsCoherentIdeal Gs (powIdeal (Desingularization.LogRegularModels.pullback A.F.X s) d) := (hI.ops hsG hsG).2.2.1 d
  have e1 : A.idealNorm I w = Desingularization.LogRegularModels.idealNorm Gs (Desingularization.LogRegularModels.pullback A.F.X I) w :=
    (hPt.norm_pull hXvar hGvar (fun R hR => hWX R hR.1) hIst.1.1 hce).symm
  have e2 : Desingularization.LogRegularModels.idealNorm Gs (Desingularization.LogRegularModels.pullback A.F.X I) w = Desingularization.LogRegularModels.idealNorm Gs (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback A.F.X s) d) D) w := by
    unfold Desingularization.LogRegularModels.idealNorm; congr 1; ext t
    constructor
    · rintro ⟨R', hR', hc', f, hf, rfl⟩
      exact ⟨R', hR', hc', f, by rw [← hIeq R' hR']; exact hf, rfl⟩
    · rintro ⟨R', hR', hc', f, hf, rfl⟩
      exact ⟨R', hR', hc', f, by rw [hIeq R' hR']; exact hf, rfl⟩
  have e3 := (hPt.norm_ops hGvar hpowG hDidl hce).1
  have e4 := (hPt.norm_ops hGvar hsG hsG hce).2.2.1 d
  have e5 : Desingularization.LogRegularModels.idealNorm Gs (Desingularization.LogRegularModels.pullback A.F.X s) w = A.idealNorm s w :=
    hPt.norm_pull hXvar hGvar (fun R hR => hWX R hR.1) hs.1.1 hce
  have e6 : Desingularization.LogRegularModels.idealNorm Gs D w = maxDerivNorm A.F s J n w := by
    rw [hD, idealNorm_taylorCoeffIdeal_eq_sSup hTP hGa w R hRG (fun x hx => hx.1) hcen
      (fun R' hR' hc' => hPt.cen_uniq hWvar hR' hRW hc' hcen) (fun R' hR' => hpt R' hR'.1)
      (fun R' hR' => hJR R' hR'.1)]
    rfl
  rw [e1, e2, e3, e4, e5, e6]
end Desingularization.SemistableReduction.BallFamilies
