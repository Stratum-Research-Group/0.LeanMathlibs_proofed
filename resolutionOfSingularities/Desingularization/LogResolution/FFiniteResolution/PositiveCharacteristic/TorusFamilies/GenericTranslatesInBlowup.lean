import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GenericTranslates
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {z : Subalgebra k K} {ν : K → ℝ} (hN : IsNoetherianRing z)
    (hν : IsNonarchimedeanMulSeminorm z ν) {l : List (LocalPresentation k K)} (hK : Preserves (wordExpansion l).τ z) : IsNonarchimedeanMulSeminorm z fun f => gaussNorm ν ((wordExpansion l).τ f) := by
  obtain ⟨τ, hτ, -⟩ := hA.word_hom l
  have := (wordExpansion l).fin
  have hK' : Preserves τ z := fun f hf => by rw [hτ]; exact hK f hf
  have e : (fun f => gaussNorm ν (τ f)) = fun f => gaussNorm ν ((wordExpansion l).τ f) := funext fun f => by rw [hτ]
  rw [← e]
  exact hG.isNonarchimedeanMulSeminorm_gaussNorm_comp τ hN hν hK'

theorem le_gaussNorm_wordExpansion (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {z : Subalgebra k K} {ν : K → ℝ} (hν : IsNonarchimedeanMulSeminorm z ν)
    {l : List (LocalPresentation k K)} (hK : Preserves (wordExpansion l).τ z) {b : K} (hb : b ∈ z) : ν b ≤ gaussNorm ν ((wordExpansion l).τ b) := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  have h := (hG.le_gaussNorm hν (hK b hb)).1 0
  have e : coeff 0 ((wordExpansion l).τ b) = b := by rw [coeff_zero_eq_constantCoeff_apply, ← hτ, hm]
  rwa [e] at h

theorem isNormalSeparatedVariety_of_isOpenIn (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (ho : IsOpenIn V W) {R : Subalgebra k K}
    (hR : R ∈ V) : IsNormalSeparatedVariety V := hV.openVar K V W hW ho ⟨R, hR⟩

theorem isGenericTranslate_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    (hN : NormalizedBlowupProperties k) {W : BirationalSpace k K} (c : PresentationChain F V) (hW : F.IsNormalizedBlowup W) (ho : IsOpenIn V W)
    (hI : F.G.IsCoveredByGradedCharts V) {w : SeminormPoint k K} (hwt : w ∈ F.tube V) {η : SeminormPoint k K} (hg : c.IsGaussPoint w η) {J : IdealSheaf k K}
    (hJ : IsStable c V J) {z ξ : Subalgebra k K} (hz : z ∈ normalizedBlowup V J) (hξ : ξ ∈ normalizedBlowup V J) (hw : w.HasCenterOn z)
    (hη : η.HasCenterOn ξ) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ := by
  have hMv := hM.var hW
  obtain ⟨z0, hz0, -, -, -, -, -, -, hdom⟩ := id hz
  have hVv : IsNormalSeparatedVariety V := isNormalSeparatedVariety_of_isOpenIn hV hMv.1 ho hz0
  have hNv := hN.var hVv hJ.1
  have hzloc : IsLocalSubalgebra z := (hB.pt (isPoint_of_mem hV hNv.1 hz)).1
  have hw0 : w.HasCenterOn z0 := hasCenter_of_dominates hw hdom
  have hl0 : c.IsPresentationWordAt z0 l := isPresentationWordAt_of_presentationsAt_eq (fun m => hC.at_dom m hVv hz0 hzloc hdom) hl
  obtain ⟨hle0, -, hf0⟩ := le_support_and_apply_eq_gaussNorm_of_isGaussPoint hA hG hC hP c hVv hI hg hz0 hw0 hl0
  have hwW : w.R ∈ W := ((hMv.2.2.2.2.2 w.R).2 ⟨hwt.1, hwt.2.1⟩).1
  have hwspec : w.R ∈ spec z0 := (hV.gen hMv.1 (ho.1 hz0)).2 ⟨hwW, hw0.1⟩
  have hloc : IsLocalizationOf z0 w.R := (hB.spec_iff.mp hwspec).2
  have hK : Preserves (wordExpansion l).τ z :=
    preserves_wordExpansion hA fun p hp => (hC.isEquivariant_and_blowup_of_isStable c hVv hI hJ).2 z hz p (isMember_of_isPresentationWordAt hl p hp)
  have hνz := isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion hA hG (isNoetherianRing_of_mem hB hV hNv.1 hz) (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hK
  have hz0z : z0 ≤ z := hdom.1
  obtain ⟨hle, hf⟩ := le_support_and_eqOn_of_isLocalizationOf (ν := fun f => gaussNorm w.v ((wordExpansion l).τ f)) hw.1 hloc hz0z hle0 hνz
    (fun b hb => le_gaussNorm_wordExpansion hA hG (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hK (hz0z hb)) hf0
  exact ⟨hf, isGenericTranslate_of_apply_eq_gaussNorm hB hV hG hP hNv.1 _ hz hξ hle hw hη hK hf⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
