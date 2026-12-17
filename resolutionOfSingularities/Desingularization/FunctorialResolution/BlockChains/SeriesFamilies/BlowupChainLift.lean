import Desingularization.SemistableReduction.SeriesFamilies.BlowupChainLift
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GoodPullbackUnitRadius
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BlowupLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
end

variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.chainLiftsToBlowupOpen (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hStableIdealSheafProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hModel : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k)
    (hBase : SubalgebraSpectrumProperties k) (hCoeffSpanProperties : CoeffSpanProperties k) (hNormBlowupChartDescription : NormalizedBlowupChartDescription k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hMM : TaylorCoeffIdealMonomial k) (hST : LogSubmersiveTaylorSubstitution k)
    (hLift : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToEquivariant k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k := by
  intro K _ _ j F V W c hW hVW hVi J V' hJ hV'
  have hgood := fun R (hR : R ∈ V') =>
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.good_pull_of_isUnit_radius k hChF hStableIdealSheafProperties hModel hVar hCoherentIdealProperties hIcl hBase hCoeffSpanProperties hNormBlowupChartDescription hNormalizedBlowupProperties hMM hST c hW hVW hVi J hJ R (hV'.1 hR)
  refine ⟨hgood, ?_⟩
  by_cases hne : V.Nonempty
  swap
  · have hV'e : ∀ R, R ∉ V' := fun R hR => by
      obtain ⟨R₀, hR₀, -⟩ := hV'.1 hR; exact hne ⟨R₀, hR₀⟩
    exact hLift (W := W) F V' c hW hVW hVi ⟨subset_rfl, hV'.2⟩ (fun ⟨R, hR⟩ => absurd hR (hV'e R))
      (fun R hR => absurd hR (hV'e R)) (fun R hR => absurd hR (hV'e R)) rfl (fun R hR => absurd hR (hV'e R))
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (Desingularization.LogRegularModels.pullback F.X F.π) := restrict_of_subset hWv.2.2.2.1 hVW.1
  have hInvJ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  obtain ⟨hNvar, -, -, hNinv⟩ := hNormBlowupChartDescription.var hVvar hJ.1.1
  have hNi := hNinv F.G hVi hJ.1.2.1
  have hEqv := hChF.eqv_of_inv_blowup c hVvar hVi hInvJ
  have hOverN : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup V J) V := fun R hR => by
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR; exact ⟨R₀, hR₀, hd⟩
  have hpullI := (hStableIdealSheafProperties.pullI c hVvar hVi hNvar hNi hOverN hEqv.2).1 (hChF.pi c hW hVW hVi).1
  have hOverVX : BirationalAlgebra.LiesOver V F.X := fun R hR => hWv.2.2.1.1 R (hVW.1 hR)
  refine hLift (W := W) F V' c hW hVW hVi ⟨subset_rfl, hV'.2⟩
    (fun hne' => hVar.openVar K V' (Desingularization.LogRegularModels.normalizedBlowup V J) hNvar hV' hne') (fun R hR => hOverN R (hV'.1 hR))
    (fun R hR => hEqv.2 R (hV'.1 hR)) rfl ?_
  intro R hR m hm p hp
  have hRN := hV'.1 hR
  obtain ⟨R₀, hR₀V, -, -, -, A, -, hRA, hdom⟩ := id hRN
  have hRloc : IsLocalSubalgebra R := (hBase.spec_iff.mp hRA).1
  have hpp : Desingularization.LogRegularModels.pullback V (Desingularization.LogRegularModels.pullback F.X F.π) R = Desingularization.LogRegularModels.pullback F.X F.π R :=
    hCoherentIdealProperties.pull_pull F.var hVvar hOverVX hRloc ⟨R₀, hR₀V, hdom⟩
  have hpa : Desingularization.LogRegularModels.pullback V (Desingularization.LogRegularModels.pullback F.X F.π) R = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.pullback F.X F.π R₀) := hCoherentIdealProperties.pull_at hVvar hR₀V hRloc hdom
  have hat := hCoherentIdealProperties.at_pt hVV hQV.1 hR₀V
  have hsubR : Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R := by
    rw [← hpp, hpa]; exact spanIn_subset (fun x hx => hdom.1 (hat.1 hx))
  have hrad : Desingularization.LogRegularModels.pullback F.X F.π R ⊆ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback F.X F.π R) := fun f hf =>
    ⟨hsubR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  refine ⟨?_, hrad, ?_, fun hU => ⟨hgood R hR m hm p hp hU, hrad⟩⟩
  · have := hpullI.2.2 m hm R hRN p hp
    rw [hpp] at this
    exact this
  · obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
    refine ⟨f, ?_, hf0⟩
    rw [← hpp, hpa]
    exact Submodule.subset_span (hT ▸ Submodule.subset_span hfT)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.chainLiftsToBlowup (hNormBlowupChartDescription : NormalizedBlowupChartDescription k) (hVar : NormalVarietyProperties k) (hModel : NormalizedBlowupModelProperties k) (h : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.ChainLiftsToBlowup k := by
  intro K _ _ j F W V c J hW hVW hVi hJ
  have hNN : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup V J) (Desingularization.LogRegularModels.normalizedBlowup V J) := by
    by_cases hne : V.Nonempty
    · exact isOpenIn_self hVar (hNormBlowupChartDescription.var (hVar.openVar K V W (hModel.var hW).1 hVW hne) hJ.1.1).1
    · refine ⟨subset_rfl, fun R hR => ?_⟩
      obtain ⟨R₀, hR₀, -⟩ := hR
      exact absurd ⟨R₀, hR₀⟩ hne
  obtain ⟨-, c', h1, h2⟩ := h c hW hVW hVi J (Desingularization.LogRegularModels.normalizedBlowup V J) hJ hNN
  exact ⟨c', h1, h2.imp (fun _ _ H R hR => (H R hR).le)⟩

end Desingularization.SemistableReduction.BallFamilies.BlowupLifts
