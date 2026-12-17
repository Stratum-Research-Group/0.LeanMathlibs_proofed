import Desingularization.SemistableReduction.SeriesFamilies.GaussFormulaNormalizedBlowup
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussFormula
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussFormula_and_isGenericTranslate_of_mem_normalizedBlowup (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k)
    (hN : NormalizedBlowupChartDescription k) {W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hW : F.IsNormalizedBlowupModel W) (ho : Desingularization.LogRegularModels.IsOpenSubspace V W)
    (hI : F.G.IsCoveredByInvariantCharts V) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hwt : w ∈ F.tube V) {η : Desingularization.LogRegularModels.SeminormPoint k K} (hg : c.IsGaussPoint w η) {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J) {z ξ : Subalgebra k K} (hz : z ∈ Desingularization.LogRegularModels.normalizedBlowup V J) (hξ : ξ ∈ Desingularization.LogRegularModels.normalizedBlowup V J) (hw : w.HasCenter z)
    (hη : η.HasCenter ξ) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((composeList l).τ f)) ∧ IsGenericTranslate (composeList l).τ z ξ := by
  have hMv := hM.var hW
  obtain ⟨z0, hz0, -, -, -, -, -, -, hdom⟩ := id hz
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := isNormalVariety_of_isOpenSubspace hV hMv.1 ho hz0
  have hNv := hN.var hVv hJ.1
  have hzloc : IsLocalSubalgebra z := (hB.pt (isPoint_of_mem hV hNv.1 hz)).1
  have hw0 : w.HasCenter z0 := hasCenter_of_dominates_of_hasCenter hw hdom
  have hl0 : c.IsPresentationWordAt z0 l := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isPresentationWordAt_of_presentationsAt_eq (fun m => hC.at_dom m hVv hz0 hzloc hdom) hl
  obtain ⟨hle0, -, hf0⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.le_and_gaussFormula_of_isGaussPoint hA hG hC hP c hVv hI hg hz0 hw0 hl0
  have hwW : w.R ∈ W := ((hMv.2.2.2.2.2 w.R).2 ⟨hwt.1, hwt.2.1⟩).1
  have hwspec : w.R ∈ Desingularization.LogRegularModels.spec z0 := (hV.gen hMv.1 (ho.1 hz0)).2 ⟨hwW, hw0.1⟩
  have hloc : IsLocalizationOf z0 w.R := (hB.spec_iff.mp hwspec).2
  have hK : PreservesCoeffs (composeList l).τ z :=
    preservesCoeffs_composeList hA fun p hp => (hC.eqv_of_inv_blowup c hVv hI hJ).2 z hz p (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl p hp)
  have hνz := isNonarchimedeanMulSeminorm_gaussNorm_composeList hA hG (isNoetherianRing_of_mem hB hV hNv.1 hz) (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) hK
  have hz0z : z0 ≤ z := hdom.1
  obtain ⟨hle, hf⟩ := gaussFormula_extend (ν := fun f => gaussNorm w.v ((composeList l).τ f)) hw.1 hloc hz0z hle0 hνz
    (fun b hb => le_gaussNorm_composeList hA hG (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) hK (hz0z hb)) hf0
  exact ⟨hf, isGenericTranslate_of_gaussFormula hB hV hG hP hNv.1 _ hz hξ hle hw hη hK hf⟩

end Desingularization.SemistableReduction.BallFamilies.GaussCenters
