import Desingularization.SemistableReduction.SeriesFamilies.GaussFormula
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem isNonarchimedeanMulSeminorm_gaussNorm_composeList (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) {z : Subalgebra k K} {ν : K → ℝ} (hN : IsNoetherianRing z)
    (hν : IsNonarchimedeanMulSeminorm z ν) {l : List (LocalPresentation k K)} (hK : PreservesCoeffs (composeList l).τ z) : IsNonarchimedeanMulSeminorm z fun f => gaussNorm ν ((composeList l).τ f) := by
  obtain ⟨τ, hτ, -⟩ := hA.word_hom l
  have := (composeList l).fin
  have hK' : PreservesCoeffs τ z := fun f hf => by rw [hτ]; exact hK f hf
  have e : (fun f => gaussNorm ν (τ f)) = fun f => gaussNorm ν ((composeList l).τ f) := funext fun f => by rw [hτ]
  rw [← e]
  exact hG.isSeminorm_gaussNorm_comp τ hN hν hK'

theorem le_gaussNorm_composeList (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) {z : Subalgebra k K} {ν : K → ℝ} (hν : IsNonarchimedeanMulSeminorm z ν)
    {l : List (LocalPresentation k K)} (hK : PreservesCoeffs (composeList l).τ z) {b : K} (hb : b ∈ z) : ν b ≤ gaussNorm ν ((composeList l).τ b) := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  have h := (hG.le_gaussNorm hν (hK b hb)).1 0
  have e : coeff 0 ((composeList l).τ b) = b := by rw [coeff_zero_eq_constantCoeff_apply, ← hτ, hm]
  rwa [e] at h

theorem isNormalVariety_of_isOpenSubspace (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (ho : Desingularization.LogRegularModels.IsOpenSubspace V W) {R : Subalgebra k K}
    (hR : R ∈ V) : Desingularization.LogRegularModels.IsNormalVariety V := hV.openVar K V W hW ho ⟨R, hR⟩

theorem gaussFormula_and_isGenericTranslate_of_mem_normalizedBlowup (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : PresentationChainWordProperties k) (hP : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k)
    (hN : NormalizedBlowupChartDescription k) {W : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) (hW : F.IsNormalizedBlowupModel W) (ho : Desingularization.LogRegularModels.IsOpenSubspace V W)
    (hI : F.G.IsCoveredByInvariantCharts V) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hwt : w ∈ F.tube V) {η : Desingularization.LogRegularModels.SeminormPoint k K} (hg : c.IsGaussPoint w η) {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : IsStable c V J) {z ξ : Subalgebra k K} (hz : z ∈ Desingularization.LogRegularModels.normalizedBlowup V J) (hξ : ξ ∈ Desingularization.LogRegularModels.normalizedBlowup V J) (hw : w.HasCenter z)
    (hη : η.HasCenter ξ) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((composeList l).τ f)) ∧ IsGenericTranslate (composeList l).τ z ξ := by
  have hMv := hM.var hW
  obtain ⟨z0, hz0, -, -, -, -, -, -, hdom⟩ := id hz
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := isNormalVariety_of_isOpenSubspace hV hMv.1 ho hz0
  have hNv := hN.var hVv hJ.1
  have hzloc : IsLocalSubalgebra z := (hB.pt (isPoint_of_mem hV hNv.1 hz)).1
  have hw0 : w.HasCenter z0 := hasCenter_of_dominates_of_hasCenter hw hdom
  have hl0 : c.IsPresentationWordAt z0 l := isPresentationWordAt_of_presentationsAt_eq (fun m => hC.at_dom m hVv hz0 hzloc hdom) hl
  obtain ⟨hle0, -, hf0⟩ := le_and_gaussFormula_of_isGaussPoint hA hG hC hP c hVv hI hg hz0 hw0 hl0
  have hwW : w.R ∈ W := ((hMv.2.2.2.2.2 w.R).2 ⟨hwt.1, hwt.2.1⟩).1
  have hwspec : w.R ∈ Desingularization.LogRegularModels.spec z0 := (hV.gen hMv.1 (ho.1 hz0)).2 ⟨hwW, hw0.1⟩
  have hloc : IsLocalizationOf z0 w.R := (hB.spec_iff.mp hwspec).2
  have hK : PreservesCoeffs (composeList l).τ z :=
    preservesCoeffs_composeList hA fun p hp => (hC.eqv_of_inv_blowup c hVv hI hJ).2 z hz p (isMember_of_isPresentationWordAt hl p hp)
  have hνz := isNonarchimedeanMulSeminorm_gaussNorm_composeList hA hG (isNoetherianRing_of_mem hB hV hNv.1 hz) (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) hK
  have hz0z : z0 ≤ z := hdom.1
  obtain ⟨hle, hf⟩ := gaussFormula_extend (ν := fun f => gaussNorm w.v ((composeList l).τ f)) hw.1 hloc hz0z hle0 hνz
    (fun b hb => le_gaussNorm_composeList hA hG (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hw) hK (hz0z hb)) hf0
  exact ⟨hf, isGenericTranslate_of_gaussFormula hB hV hG hP hNv.1 _ hz hξ hle hw hη hK hf⟩

end Desingularization.SemistableReduction.BallFamilies.GaussCenters
