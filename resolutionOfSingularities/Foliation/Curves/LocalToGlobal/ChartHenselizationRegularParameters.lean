import Foliation.Curves.LocalToGlobal.ChartRingIndEtale
import Foliation.Curves.LocalToGlobal.IndEtaleRegularFact
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

theorem _root_.Foliation.Curves.LocalToGlobal.isRegularLocalRing_R_with_parameters (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : Curves.LocalToGlobal.RegularSystemOfParametersAlgebraicIndependent.{u})
    (hEx : Curves.LocalToGlobal.ExistsHenselizationOfNormalLocalDomain.{u}) (hIR : Curves.LocalToGlobal.RegularOfLocalIndEtaleOverRegular.{u}) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    ∃ _ : IsRegularLocalRing (S.chartScaledHenselization c M),
      Ideal.span {a : S.chartScaledHenselization c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
        ∃ i, (a : E) = S.scaledParam M i} = IsLocalRing.maximalIdeal (S.chartScaledHenselization c M) ∧
      ringKrullDim (S.chartScaledHenselization c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞) := by
  have hle := Curves.LocalToGlobal.chartPolynomialLocalization_le_R hS h7 hc hM
  have hInd := Curves.LocalToGlobal.R_localIndEtale_over_chartPolynomialLocalization hS hL1 h7 hReg hEx hc hM hle
  obtain ⟨-, -, hPreg, hPspan, hPdim⟩ := Curves.LocalToGlobal.isRegularLocalRing_chartPolynomialLocalization_and_ringKrullDim hS hL1 h7 hReg hc hM
  letI : Algebra (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  obtain ⟨instH, -⟩ := (chartRing_omega_subset_R_le_Oc_isHenselianLocalAt hS c hc hM).2.2
  haveI : IsLocalRing (S.chartScaledHenselization c M) := instH.toIsLocalRing
  obtain ⟨hRreg, hRdim⟩ := hIR (S.chartPolynomialLocalization c M) (S.chartScaledHenselization c M) hInd
  have hmap := Curves.Local.Uniformization.map_maximalIdeal_of_localIndEtale hInd
  refine ⟨hRreg, ?_, by rw [hRdim, hPdim]⟩
  rw [← hmap, ← hPspan, Ideal.map_span]
  congr 1
  ext a
  constructor
  · intro ha
    rcases ha with ⟨i, hi⟩ | ⟨p, hp⟩ | ⟨i, hi⟩
    · exact ⟨⟨_, Curves.LocalToGlobal.chartVars_mem_chartPolynomialLocalization hS h7 hc hM (.inl i)⟩, Or.inl ⟨i, rfl⟩, Subtype.ext hi.symm⟩
    · exact ⟨⟨_, Curves.LocalToGlobal.chartVars_mem_chartPolynomialLocalization hS h7 hc hM (.inr (.inl p))⟩, Or.inr (Or.inl ⟨p, rfl⟩),
        Subtype.ext hp.symm⟩
    · exact ⟨⟨_, Curves.LocalToGlobal.chartVars_mem_chartPolynomialLocalization hS h7 hc hM (.inr (.inr i))⟩, Or.inr (Or.inr ⟨i, rfl⟩),
        Subtype.ext hi.symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact hb

end Foliation.CodimOne.CurvesInputs
