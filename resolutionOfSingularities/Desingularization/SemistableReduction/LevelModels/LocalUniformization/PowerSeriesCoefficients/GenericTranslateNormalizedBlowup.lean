import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}

theorem isBoundedMulSeminorm_gaussNorm_expansionOfList (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) {z : Subalgebra vk.integer K} {ν : K → ℝ} {l : List (LocalPresentation vk K)} (hN : IsPoint z ∨ GlobalPrincipalization.IsAffineChart z)
    (hlv : MapsFieldOfDefinitionToPowerSeries vk (expansionOfList l).τ) (hν : IsBoundedMulSeminorm z ν) (hK : MapsCoeffsInto (expansionOfList l).τ z) : IsBoundedMulSeminorm z fun f => gaussNorm ν ((expansionOfList l).τ f) := by
  obtain ⟨τ, hτ, -⟩ := hA.word_hom l
  have := (expansionOfList l).fin
  have hK' : MapsCoeffsInto τ z := fun f hf => by rw [hτ]; exact hK f hf
  have hlv' : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by rw [show ⇑τ = (expansionOfList l).τ from funext hτ]; exact hlv
  have e : (fun f => gaussNorm ν (τ f)) = fun f => gaussNorm ν ((expansionOfList l).τ f) := funext fun f => by rw [hτ]
  rw [← e]
  exact hG.gaussNorm_comp_isBoundedMulSeminorm τ hN hlv' hν hK'

theorem le_gaussNorm_expansionOfList (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) {z : Subalgebra vk.integer K} {ν : K → ℝ} (hν : IsBoundedMulSeminorm z ν)
    {l : List (LocalPresentation vk K)} (hK : MapsCoeffsInto (expansionOfList l).τ z) {b : K} (hb : b ∈ z) : ν b ≤ gaussNorm ν ((expansionOfList l).τ b) := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  have h := (hG.le_gaussNorm hν (hK b hb)).1 0
  have e : coeff 0 ((expansionOfList l).τ b) = b := by rw [coeff_zero_eq_constantCoeff_apply, ← hτ, hm]
  rwa [e] at h

theorem isSeparatedVariety_of_isOpenSubspace (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) (ho : IsOpenSubspace V W) {R : Subalgebra vk.integer K}
    (hR : R ∈ V) : IsSeparatedVariety V := hV.openVar K V W hW ho ⟨R, hR⟩

theorem isGenericTranslate_of_mem_normalizedBlowup (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk) (hM : ModelProperties vk)
    (hN : NormalizedBlowupProperties vk) {W : ModelSpace vk K} (c : PresentationChain F V) (hW : F.IsAdmissibleBlowup W) (ho : IsOpenSubspace V W)
    (hI : F.G.IsCoveredByHomogeneousCharts V) {w : SeminormPoint vk K} (hwt : w ∈ F.tube V) {η : SeminormPoint vk K} (hg : c.IsGaussPoint w η) {J : IdealSheaf vk K}
    (hJ : IsStable c V J) {z ξ : Subalgebra vk.integer K} (hz : z ∈ normalizedBlowup V J) (hξ : ξ ∈ normalizedBlowup V J) (hw : w.HasCenter z)
    (hη : η.HasCenter ξ) {l : List (LocalPresentation vk K)} (hl : c.IsPresentationWordAt z l) :
    (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) ∧ IsGenericTranslate (expansionOfList l).τ z ξ := by
  have hMv := hM.var hW
  obtain ⟨z0, hz0, -, -, -, -, -, -, hdom⟩ := id hz
  have hVv : IsSeparatedVariety V := isSeparatedVariety_of_isOpenSubspace hV hMv.1 ho hz0
  have hNv := hN.var hVv hJ.1
  have hzloc : IsLocalSubalgebra z := (hB.pt (isPoint_of_mem hV hNv.1 hz)).1
  have hw0 : w.HasCenter z0 := hasCenter_of_dominates hw hdom
  have hl0 : c.IsPresentationWordAt z0 l := isPresentationWordAt_of_presentationsAt_eq (fun m => hC.at_dom m hVv hz0 hzloc hdom) hl
  obtain ⟨hle0, -, hf0⟩ := le_support_and_eq_gaussNorm_of_isGaussPoint hA hG hC hP c hVv hI hg hz0 hw0 hl0
  have hwW : w.R ∈ W := ((hMv.2.2.2.2.2 w.R).2 ⟨hwt.1, hwt.2.1⟩).1
  have hwspec : w.R ∈ spec z0 := (hV.gen hMv.1 (ho.1 hz0)).2 ⟨hwW, hw0.1⟩
  have hloc : IsLocalizationOf z0 w.R := (hB.spec_iff.mp hwspec).2
  have hK : MapsCoeffsInto (expansionOfList l).τ z :=
    mapsCoeffsInto_expansionOfList hA fun p hp => (hC.isEquivariant_and_isEquivariant_blowup c hVv hI hJ).2 z hz p (isMember_of_isPresentationWordAt hl p hp)
  have hνz := isBoundedMulSeminorm_gaussNorm_expansionOfList hA hG (Or.inl (isPoint_of_mem hV hNv.1 hz)) (mapsFieldOfDefinitionToPowerSeries_of_isPresentationWordAt c hl) (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) hK
  have hz0z : z0 ≤ z := hdom.1
  obtain ⟨hle, hf⟩ := le_support_and_eq_of_isLocalizationOf (ν := fun f => gaussNorm w.v ((expansionOfList l).τ f)) hw.1 hloc hz0z hle0 hνz
    (fun b hb => le_gaussNorm_expansionOfList hA hG (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) hK (hz0z hb)) hf0
  exact ⟨hf, isGenericTranslate_expansionOfList_of_eq_gaussNorm hB hV hA hG hP hNv.1 (mapsFieldOfDefinitionToPowerSeries_of_isPresentationWordAt c hl) hz hξ hle hw hη hK hf⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent
