import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalMonomialScaling
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadiusUnitLocus
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem isLogRegular_normalizedBlowup_of_isUnitIn_radius (hChF : ChainProperties k) (hStabilityProperties : StabilityProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k)
    (hBase : SubalgebraSpecProperties k) (hPowerSeriesMapProperties : PowerSeriesMapProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hNormalizedBlowupUniversal : NormalizedBlowupUniversalProperties k) (hMM : TaylorCoeffIdealMonomial k) (hST : TaylorSubstitutionOfLogSubmersive k)
    (hML : MonomialOverNormalizedChart k)
    {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (c : PresentationChain F V)
    (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hVi : F.G.IsCoveredByGradedCharts V) (J : IdealSheaf k K) (hJ : c.IsStableIdeal V J) :
    ∀ R ∈ normalizedBlowup V J, ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, IsUnitIn R p.T → IsLogRegular (pullback F.X F.π) R ∧
      ∀ R₀ ∈ V, Dominates R R₀ → IsMonomialLocalizationOver (pullback F.X F.π) R₀ R := by
  intro R hRN m hm p hp hU
  obtain ⟨R₀, hR₀V, -, -, -, A, -, hRA, hdom⟩ := id hRN
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW ⟨R₀, hR₀V⟩
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hRloc : IsLocalSubalgebra R := (hBase.spec_iff.mp hRA).1
  have hp₀ : p ∈ m.presentationsAt R₀ := by rw [← hChF.at_dom m hVvar hR₀V hRloc hdom]; exact hp
  have hU₀ : IsUnitIn R₀ p.T := by
    have hT : p.T ∈ R₀ := (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hR₀V (Or.inr ⟨m, hm, hp₀⟩)).2.1
    by_contra hn
    exact (hdom.2 ⟨hT, hn⟩).2 hU
  set U : BirationalSpace k K := {S ∈ V | ∃ q ∈ m.presentationsAt S, IsUnitIn S q.T} with hUdef
  have hR₀U : R₀ ∈ U := ⟨hR₀V, p, hp₀, hU₀⟩
  obtain ⟨hUV, hclos⟩ := radiusUnitLocus_isOpenIn_and_descends k hChF hBase c hW hVW hVi hVvar m hm
  have hUvar := hVar.openVar K U V hVvar hUV ⟨R₀, hR₀U⟩
  have hUW : IsOpenIn U W := ⟨fun S hS => hVW.1 hS.1, hUV.2⟩
  have hUi := (hStabilityProperties.compl c hVvar hVi hUV ⟨R₀, hR₀U⟩ hclos).2
  have hsubm : ∀ S ∈ U, ∃ q ∈ m.presentationsAt S, IsLogSubmersive (pullback F.X F.π) S (wordExpansion [c.tor, q]) := by
    rintro S ⟨hSV, q, hq, hUq⟩
    exact ⟨q, hq, c.unit m hm S hSV q hq hUq⟩
  have hgoodU : ∀ S ∈ U, IsLogRegular (pullback F.X F.π) S := by
    intro S hS
    obtain ⟨q, -, C, -⟩ := hsubm S hS
    exact ⟨C⟩
  have hQU : F.IsAdmissibleIdeal U J := isAdmissibleIdeal_of_subset hJ.1 (fun S hS => hS.1)
  obtain ⟨MI, -, hMI, hlog⟩ := hMM K j F W U J hW hUW hUi hgoodU hQU
  have hInvJ : IsStable c V J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvπ := (hChF.pi c hW hVW hVi).1
  have hEqvV : IsEquivariant c V := (hChF.isEquivariant_and_blowup_of_isStable c hVvar hVi hInvJ).1
  have hSJ := (hStabilityProperties.icl_rad c hVvar hVi hEqvV hInvJ).1
  have hSπ := (hStabilityProperties.icl_rad c hVvar hVi hEqvV hInvπ).2
  have hmono : ∀ S ∈ U, IsMonomialIdeal (pullback F.X F.π) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) S := by
    intro S hS
    have hSV : S ∈ V := hS.1
    obtain ⟨q, hq, hsub⟩ := hsubm S hS
    obtain ⟨c₀, τ₀, hmv, hTay, -⟩ := (hMI S hS).1
    obtain ⟨τ, hτ, hτmv⟩ := hPowerSeriesMapProperties.word_hom [c.tor, q]
    have hmem : ∀ q' ∈ [c.tor, q], IsMember c S q' := by
      intro q' hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨m, hm, hq⟩
    have hτeq : (τ : K → MvPowerSeries _ K) = (wordExpansion [c.tor, q]).τ := funext hτ
    have hkS : Preserves τ S := by
      rw [hτeq]
      exact hPowerSeriesMapProperties.word_keeps _ S.zero_mem (fun q' hq' => (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hSV (hmem q' hq')).1)
    have hat := hIdealSheafProperties.at_pt hVV hQV.1 hSV
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
    have hkrad : Preserves τ (radicalIn S (pullback F.X F.π S)) := by
      rw [hτeq]
      exact hPowerSeriesMapProperties.word_keeps _ ⟨S.zero_mem, 1, by rw [pow_one]; exact (Submodule.span S _).zero_mem⟩
        (fun q' hq' => hSπ.2 S hSV q' (hmem q' hq'))
    have hST' := hST (pullback F.X F.π) S c₀ τ₀ (by obtain ⟨B, hB, hSpecEq, -⟩ := hVar.pt hVvar hSV; exact ⟨B, hB, hSpecEq⟩)
      hat.1 ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩ hmv hTay _ τ hτ hτmv hkS
      (fun g hg => hkrad g ⟨hat.1 hg, 1, by rw [pow_one]; exact Submodule.subset_span hg⟩)
    have hPt : IsPoint S := by obtain ⟨B, hB, hSpecEq, -⟩ := hVar.pt hVvar hSV; exact ⟨B, hB, hSpecEq⟩
    have hJS : J S ⊆ S := (hIdealSheafProperties.at_pt hVV hJ.1.1 hSV).1
    have hsubS : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal S (J S) ⊆ S := fun x hx => (hIcl.sub (hBase.pt hPt).2.1 hJS hx).1
    exact (hST'.2.2 hsub).2 (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal S (J S)) hsubS hIcl.span.1 (by
      rw [hτeq]
      exact hPowerSeriesMapProperties.word_keeps _ (hIcl.span.2.2.1 (Submodule.span S _).zero_mem)
        (fun q' hq' => hSJ.2 S hSV q' (hmem q' hq')))
  have hlb : IsLogBlowup (pullback F.X F.π) U (normalizedBlowup U (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J)) := ⟨Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J, hIcl.idl hQU.1, hmono, rfl⟩
  have hRU : R ∈ normalizedBlowup U (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) := by
    rw [← hNormalizedBlowupUniversal.icl hUvar hQU.1 (hIcl.idl hQU.1) (fun S _ => hIcl.span.2.2.2.symm),
      (hNormalizedBlowupProperties.res hVvar hJ.1.1 hUV).1]
    exact ⟨hRN, R₀, hR₀U, hdom⟩
  refine ⟨(hlog _ hlb R hRU).1, fun R₁ hR₁ hd₁ => ?_⟩
  obtain rfl : R₁ = R₀ := hVar.dom_eq hVvar hR₁ hR₀V hRloc hd₁ hdom
  have hPt₀ : IsPoint R₁ := by obtain ⟨B, hB, hSpecEq, -⟩ := hVar.pt hVvar hR₀V; exact ⟨B, hB, hSpecEq⟩
  have hPtR : IsPoint R := by
    obtain ⟨B, hB, hSpecEq, -⟩ := hVar.pt (hNormalizedBlowupProperties.var hVvar hJ.1.1).1 hRN; exact ⟨B, hB, hSpecEq⟩
  obtain ⟨T, hTsub, hTfin, hTspan⟩ := hBase.fin_span (A := R₁) (S := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J R₁ ∩ monomials (pullback F.X F.π) R₁)
    (hBase.pt hPt₀).2.2.2.1 (fun x hx => hx.2.1)
  have hJT : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J R₁ = spanIn R₁ T := (hmono R₁ hR₀U).trans hTspan.symm
  obtain ⟨s, hsT, -, hSs⟩ := (hNormalizedBlowupProperties.at_pt hUvar (hIcl.idl hQU.1) hR₀U hJT).1 ⟨hRU, hdom.1⟩
  have hOverVX : BirationalSubalgebras.LiesOver V F.X := fun R hR => hWv.2.2.1.1 R (hVW.1 hR)
  have hpa : pullback F.X F.π R = spanIn R (pullback F.X F.π R₁) :=
    (hIdealSheafProperties.pull_pull F.var hVvar hOverVX hRloc ⟨R₁, hR₀V, hdom⟩).symm.trans (hIdealSheafProperties.pull_at hVvar hR₀V hRloc hdom)
  refine hML K _ R₁ R hPt₀ hPtR (hIdealSheafProperties.at_pt hVV hQV.1 hR₀V).1 (fun f hf => by rw [hpa]; exact Submodule.subset_span hf)
    hpa.le (hgoodU _ hR₀U) _ (hTfin.image _) ?_ hSs
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, (hTsub ht).2, s, (hTsub hsT).2, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
