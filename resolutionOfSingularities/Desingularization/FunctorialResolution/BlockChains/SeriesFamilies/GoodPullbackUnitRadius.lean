import Desingularization.SemistableReduction.SeriesFamilies.GoodPullbackUnitRadius
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.UnitRadiusLocusOpen
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BlowupLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.good_pull_of_isUnit_radius (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hStableIdealSheafProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hModel : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k)
    (hBase : SubalgebraSpectrumProperties k) (hCoeffSpanProperties : CoeffSpanProperties k) (hNormalizedBlowupChart : NormalizedBlowupChartDescription k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hMM : TaylorCoeffIdealMonomial k) (hST : LogSubmersiveTaylorSubstitution k)
    {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    (hW : F.IsNormalizedBlowupModel W) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hVi : F.G.IsCoveredByInvariantCharts V) (J : Desingularization.LogRegularModels.IdealSheaf k K) (hJ : c.IsStable V J) :
    ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup V J, ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, Desingularization.LogRegularModels.IsUnitIn R p.T → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R := by
  intro R hRN m hm p hp hU
  obtain ⟨R₀, hR₀V, -, -, -, A, -, hRA, hdom⟩ := id hRN
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW ⟨R₀, hR₀V⟩
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (Desingularization.LogRegularModels.pullback F.X F.π) := restrict_of_subset hWv.2.2.2.1 hVW.1
  have hRloc : IsLocalSubalgebra R := (hBase.spec_iff.mp hRA).1
  have hp₀ : p ∈ m.presentationsAt R₀ := by rw [← hChF.at_dom m hVvar hR₀V hRloc hdom]; exact hp
  have hU₀ : Desingularization.LogRegularModels.IsUnitIn R₀ p.T := by
    have hT : p.T ∈ R₀ := (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hR₀V (Or.inr ⟨m, hm, hp₀⟩)).2.1
    by_contra hn
    exact (hdom.2 ⟨hT, hn⟩).2 hU
  set U : Desingularization.LogRegularModels.Model k K := {S ∈ V | ∃ q ∈ m.presentationsAt S, Desingularization.LogRegularModels.IsUnitIn S q.T} with hUdef
  have hR₀U : R₀ ∈ U := ⟨hR₀V, p, hp₀, hU₀⟩
  obtain ⟨hUV, hclos⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.isOpenIn_isUnit_radius_locus_and_descends k hChF hBase c hW hVW hVi hVvar m hm
  have hUvar := hVar.openVar K U V hVvar hUV ⟨R₀, hR₀U⟩
  have hUW : Desingularization.LogRegularModels.IsOpenSubspace U W := ⟨fun S hS => hVW.1 hS.1, hUV.2⟩
  have hUi := (hStableIdealSheafProperties.compl c hVvar hVi hUV ⟨R₀, hR₀U⟩ hclos).2
  have hsubm : ∀ S ∈ U, ∃ q ∈ m.presentationsAt S, IsLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) S (composeList [c.tor, q]) := by
    rintro S ⟨hSV, q, hq, hUq⟩
    exact ⟨q, hq, c.unit m hm S hSV q hq hUq⟩
  have hgoodU : ∀ S ∈ U, Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) S := by
    intro S hS
    obtain ⟨q, -, C, -⟩ := hsubm S hS
    exact ⟨C⟩
  have hQU : F.IsAdmissibleIdeal U J := restrict_of_subset hJ.1 (fun S hS => hS.1)
  obtain ⟨MI, -, hMI, hlog⟩ := hMM K j F W U J hW hUW hUi hgoodU hQU
  have hInvJ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvπ := (hChF.pi c hW hVW hVi).1
  have hEqvV : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c V := (hChF.eqv_of_inv_blowup c hVvar hVi hInvJ).1
  have hSJ := (hStableIdealSheafProperties.icl_rad c hVvar hVi hEqvV hInvJ).1
  have hSπ := (hStableIdealSheafProperties.icl_rad c hVvar hVi hEqvV hInvπ).2
  have hmono : ∀ S ∈ U, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) S := by
    intro S hS
    have hSV : S ∈ V := hS.1
    obtain ⟨q, hq, hsub⟩ := hsubm S hS
    obtain ⟨c₀, τ₀, hmv, hTay, -⟩ := (hMI S hS).1
    obtain ⟨τ, hτ, hτmv⟩ := hCoeffSpanProperties.word_hom [c.tor, q]
    have hmem : ∀ q' ∈ [c.tor, q], _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c S q' := by
      intro q' hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨m, hm, hq⟩
    have hτeq : (τ : K → MvPowerSeries _ K) = (composeList [c.tor, q]).τ := funext hτ
    have hkS : PreservesCoeffs τ S := by
      rw [hτeq]
      exact hCoeffSpanProperties.word_keeps _ S.zero_mem (fun q' hq' => (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hSV (hmem q' hq')).1)
    have hat := hCoherentIdealProperties.at_pt hVV hQV.1 hSV
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
    have hkrad : PreservesCoeffs τ (Desingularization.LogRegularModels.radical S (Desingularization.LogRegularModels.pullback F.X F.π S)) := by
      rw [hτeq]
      exact hCoeffSpanProperties.word_keeps _ ⟨S.zero_mem, 1, by rw [pow_one]; exact (Submodule.span S _).zero_mem⟩
        (fun q' hq' => hSπ.2 S hSV q' (hmem q' hq'))
    have hST' := hST (Desingularization.LogRegularModels.pullback F.X F.π) S c₀ τ₀ (by obtain ⟨B, hB, hSB, -⟩ := hVar.pt hVvar hSV; exact ⟨B, hB, hSB⟩)
      hat.1 ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩ hmv hTay _ τ hτ hτmv hkS
      (fun g hg => hkrad g ⟨hat.1 hg, 1, by rw [pow_one]; exact Submodule.subset_span hg⟩)
    have hPt : IsPoint S := by obtain ⟨B, hB, hSB, -⟩ := hVar.pt hVvar hSV; exact ⟨B, hB, hSB⟩
    have hJS : J S ⊆ S := (hCoherentIdealProperties.at_pt hVV hJ.1.1 hSV).1
    have hsubS : Desingularization.LogRegularModels.integralClosureIdeal S (J S) ⊆ S := fun x hx => (hIcl.sub (hBase.pt hPt).2.1 hJS hx).1
    exact (hST'.2.2 hsub).2 (Desingularization.LogRegularModels.integralClosureIdeal S (J S)) hsubS hIcl.span.1 (by
      rw [hτeq]
      exact hCoeffSpanProperties.word_keeps _ (hIcl.span.2.2.1 (Submodule.span S _).zero_mem)
        (fun q' hq' => hSJ.2 S hSV q' (hmem q' hq')))
  have hlb : IsLogBlowup (Desingularization.LogRegularModels.pullback F.X F.π) U (Desingularization.LogRegularModels.normalizedBlowup U (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J)) := ⟨Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J, hIcl.idl hQU.1, hmono, rfl⟩
  have hRU : R ∈ Desingularization.LogRegularModels.normalizedBlowup U (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) := by
    rw [← hNormalizedBlowupProperties.icl hUvar hQU.1 (hIcl.idl hQU.1) (fun S _ => hIcl.span.2.2.2.symm),
      (hNormalizedBlowupChart.res hVvar hJ.1.1 hUV).1]
    exact ⟨hRN, R₀, hR₀U, hdom⟩
  exact (hlog _ hlb R hRU).1

end Desingularization.SemistableReduction.BallFamilies.BlowupLifts
