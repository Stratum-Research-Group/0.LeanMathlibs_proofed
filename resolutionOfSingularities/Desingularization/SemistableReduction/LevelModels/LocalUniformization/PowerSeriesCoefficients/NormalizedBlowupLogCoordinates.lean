import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RadiusUnitLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GenericTranslate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem hasLogCoordinates_of_mem_normalizedBlowup (hChF : ChainProperties vk) (hStabilityProperties : StabilityProperties vk) (hModel : ModelProperties vk) (hVar : VarietyProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hIcl : IntegralClosureOfIdealProperties vk)
    (hBase : SpecLocalizationProperties vk) (hCoeffSpanProperties : CoeffSpanProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) (hNormalizedBlowupUniversal : NormalizedBlowupUniversalProperty vk) (hMM : LogDerivativeClosureMonomial vk) (hST : LogSubmersiveTaylorSubstitution vk)
    {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K} (c : PresentationChain F V)
    (hW : F.IsAdmissibleBlowup W) (hVW : IsOpenSubspace V W) (hVi : F.G.IsCoveredByHomogeneousCharts V) (J : IdealSheaf vk K) (hJ : c.IsStableIdeal V J) :
    ∀ R ∈ normalizedBlowup V J, ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, IsUnitIn R p.T → HasLogCoordinates (pullback F.X F.π) R := by
  intro R hRN m hm p hp hU
  obtain ⟨R₀, hR₀V, -, -, -, A, -, hRA, hdom⟩ := id hRN
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW ⟨R₀, hR₀V⟩
  have hVV := isOpenSubspace_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hRloc : IsLocalSubalgebra R := (hBase.spec_iff.mp hRA).1
  have hp₀ : p ∈ m.presentationsAt R₀ := by rw [← hChF.at_dom m hVvar hR₀V hRloc hdom]; exact hp
  have hU₀ : IsUnitIn R₀ p.T := by
    have hT : p.T ∈ R₀ := (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hR₀V (Or.inr ⟨m, hm, hp₀⟩)).2.1
    by_contra hn
    exact (hdom.2 ⟨hT, hn⟩).2 hU
  set U : ModelSpace vk K := {S ∈ V | ∃ q ∈ m.presentationsAt S, IsUnitIn S q.T} with hUdef
  have hR₀U : R₀ ∈ U := ⟨hR₀V, p, hp₀, hU₀⟩
  obtain ⟨hUV, hclos⟩ := isOpenSubspace_radiusUnitLocus vk hChF hBase c hW hVW hVi hVvar m hm
  have hUvar := hVar.openVar K U V hVvar hUV ⟨R₀, hR₀U⟩
  have hUW : IsOpenSubspace U W := ⟨fun S hS => hVW.1 hS.1, hUV.2⟩
  have hUi := (hStabilityProperties.compl c hVvar hVi hUV ⟨R₀, hR₀U⟩ hclos).2
  have hsubm : ∀ S ∈ U, ∃ q ∈ m.presentationsAt S, LogSubmersive (pullback F.X F.π) S (expansionOfList [c.tor, q]) := by
    rintro S ⟨hSV, q, hq, hUq⟩
    exact ⟨q, hq, c.unit m hm S hSV q hq hUq⟩
  have hgoodU : ∀ S ∈ U, HasLogCoordinates (pullback F.X F.π) S := by
    intro S hS
    obtain ⟨q, -, C, -⟩ := hsubm S hS
    exact ⟨C⟩
  have hQU : F.IsAdmissibleIdeal U J := isAdmissibleIdeal_of_subset hJ.1 (fun S hS => hS.1)
  obtain ⟨MI, -, hMI, hlog⟩ := hMM K j F W U J hW hUW hUi hgoodU hQU
  have hInvJ : IsStable c V J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvπ := (hChF.pi c hW hVW hVi).1
  have hEqvV : IsEquivariant c V := (hChF.isEquivariant_and_isEquivariant_blowup c hVvar hVi hInvJ).1
  have hSJ := (hStabilityProperties.icl_rad c hVvar hVi hEqvV hInvJ).1
  have hSπ := (hStabilityProperties.icl_rad c hVvar hVi hEqvV hInvπ).2
  have hmono : ∀ S ∈ U, IsMonomialIdeal (pullback F.X F.π) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) S := by
    intro S hS
    have hSV : S ∈ V := hS.1
    obtain ⟨q, hq, hsub⟩ := hsubm S hS
    obtain ⟨c₀, τ₀, hmv, hTay, -⟩ := (hMI S hS).1
    obtain ⟨τ, hτ, hτmv⟩ := hCoeffSpanProperties.word_hom [c.tor, q]
    have hmem : ∀ q' ∈ [c.tor, q], IsMember c S q' := by
      intro q' hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨m, hm, hq⟩
    have hτeq : (τ : K → MvPowerSeries _ K) = (expansionOfList [c.tor, q]).τ := funext hτ
    have hkS : MapsCoeffsInto τ S := by
      rw [hτeq]
      exact hCoeffSpanProperties.word_keeps _ S.zero_mem (fun q' hq' => (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hSV (hmem q' hq')).1)
    have hat := hIdealSheafProperties.at_pt hVV hQV.1 hSV
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
    have hkrad : MapsCoeffsInto τ (radical S (pullback F.X F.π S)) := by
      rw [hτeq]
      exact hCoeffSpanProperties.word_keeps _ ⟨S.zero_mem, 1, by rw [pow_one]; exact (Submodule.span S _).zero_mem⟩
        (fun q' hq' => hSπ S hSV q' (hmem q' hq'))
    have hST' := hST (pullback F.X F.π) S c₀ τ₀ (by obtain ⟨B, hB, hSB, -⟩ := hVar.pt hVvar hSV; exact ⟨B, hB, hSB⟩)
      hat.1 ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩ hmv hTay _ τ hτ hτmv (by rw [hτeq]; exact GaussPointDescent.mapsFieldOfDefinitionToPowerSeries_of_isMember c hmem) hkS
      (fun g hg => hkrad g ⟨hat.1 hg, 1, by rw [pow_one]; exact Submodule.subset_span hg⟩)
    have hPt : IsPoint S := by obtain ⟨B, hB, hSB, -⟩ := hVar.pt hVvar hSV; exact ⟨B, hB, hSB⟩
    have hJS : J S ⊆ S := (hIdealSheafProperties.at_pt hVV hJ.1.1 hSV).1
    have hsubS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal S (J S) ⊆ S := fun x hx => (hIcl.sub (hBase.pt hPt).2.1 hJS hx).1
    exact (hST'.2.2 hsub).2 (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal S (J S)) hsubS hIcl.span.1 (by
      rw [hτeq]
      exact hCoeffSpanProperties.word_keeps _ (hIcl.span.2.2.1 (Submodule.span S _).zero_mem)
        (fun q' hq' => hSJ.2 S hSV q' (hmem q' hq')))
  have hlb : IsLogBlowup (pullback F.X F.π) U (normalizedBlowup U (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J)) := ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J, hIcl.idl hQU.1, hmono, rfl⟩
  have hRU : R ∈ normalizedBlowup U (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal J) := by
    rw [← hNormalizedBlowupUniversal.icl hUvar hQU.1 (hIcl.idl hQU.1) (fun S _ => hIcl.span.2.2.2.symm),
      (hNormalizedBlowupProperties.res hVvar hJ.1.1 hUV).1]
    exact ⟨hRN, R₀, hR₀U, hdom⟩
  exact (hlog _ hlb R hRU).1

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup
