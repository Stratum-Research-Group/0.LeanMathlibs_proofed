import Foliation.Curves.LocalToGlobal.HenselianChartRings
import Foliation.Curves.LocalToGlobal.StrictHenselApproxModParams
import Foliation.Curves.LocalToGlobal.NormalizedDerivationFormulaOfCoefficientField
import Foliation.Curves.LocalToGlobal.GoodnessOfScaledDerivation
import Foliation.Curves.LocalToGlobal.MonomialFormsInHenselRing
import Foliation.Curves.LocalToGlobal.KummerCoverOfChart
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
import Foliation.Curves.LocalToGlobal.NormalLocalDomainHenselizationExists
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat
import Foliation.Algebra.EssentiallyEtaleNormal
import Foliation.Algebra.EssentiallyEtaleRegular
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.InertiaFieldCriterion

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

def StrictHenselIsHenselization : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E), S.IsStandard → IsHenselizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.strictHenselization S.residueEvalKernel

def HenselOmegaIsLocalIndEtale : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E), S.IsStandard →
    ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField) →
      ∀ hle : localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel,
        @Algebra.LocalIndEtale (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra

def ChartHenselIsRegularWithFreeDerivations : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E), S.IsStandard →
    ∀ (c : TowerChart S.frame S.extendedTower), c.IsTowerChart → ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) →
      (∃ _ : IsRegularLocalRing (S.chartScaledHenselization c M),
        Ideal.span {a : S.chartScaledHenselization c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
          ∃ i, (a : E) = S.scaledParam M i} = IsLocalRing.maximalIdeal (S.chartScaledHenselization c M) ∧
        ringKrullDim (S.chartScaledHenselization c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞)) ∧
      ∃ θ : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Derivation k E E,
        (∀ e, θ e ∈ S.chartLogDerivations c M) ∧
        (∀ e e', S.ActsAsDualCoordinate c M θ e e') ∧
        ∀ V ∈ S.chartLogDerivations c M, ∃ g : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → E,
          (∀ e, g e ∈ S.chartScaledHenselization c M) ∧ V = ∑ e, g e • θ e

def ChartHenselIsIndEtaleOverCoordinateRing : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S), S.IsStandard → Ch.IsValid → ChartRingIndEtaleOverRegularLocal S Ch

section Ledger

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem coefficientFieldLifts_of_strictHenselIsHenselization (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) (h8 : StrictHenselIsHenselization.{u}) : CoefficientFieldLifts S :=
  StrictHenselianSetting.coefficientFieldLifts_of_isHenselizationAt hS regularSystemOfParametersAlgebraicIndependent (h8 k Ω E S hS)

theorem frameFacts_of_isStandard (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) :
    BlockRingHenselisationOverHenselianBase S.residueField S.frame ∧ ChartRingsRegularHenselisation S.residueField S.frame ∧ ExistsChartWithRequirements S.residueField S.frame ∧ ChartDerivationLatticeBasis S.residueField S.frame ∧ ChartGoodPerturbationInvariance S.residueField S.frame ∧
      BaseMonomialMembership S.residueField S.frame := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h5, -, h7, d5, -, h8, -, -, h10, -, h12, -⟩ :=
    allStatements_of_std S.residueField S.frame hS.frame_standard
  exact ⟨h5, h7, h8, h10, h12, d5⟩

theorem lemmaChain_of_isStandard_of_claims (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hCh : Ch.IsValid)
    (h8 : StrictHenselIsHenselization.{u}) (h4 : HenselOmegaIsLocalIndEtale.{u}) (hRest : ChartHenselIsRegularWithFreeDerivations.{u})
    (hin : ChartHenselIsIndEtaleOverCoordinateRing.{u}) :
    CoefficientFieldLifts S ∧ ValuationRingPreimageHenselian S ∧ MemScaledHenselizationForLargeExponents S ∧ ScaledHenselizationPassesDown S ∧ TowerDerivationsBoundedOnCharts S ∧ ChartScaledHenselizationIsRegular S ∧ ResidueDerivationExtension S Ch ∧ DualDerivationsExist S ∧ PrincipalPartApproximation S Ch ∧ ScaledDerivationIsGood S Ch ∧
      ChartRingContainsAffineRing S Ch ∧ GaloisClosureChartEtale S Ch := by
  obtain ⟨c5, c7, -, c10, c12, cd5⟩ := frameFacts_of_isStandard S hS
  have l1 : CoefficientFieldLifts S := coefficientFieldLifts_of_strictHenselIsHenselization S hS h8
  have hReg := regularSystemOfParametersAlgebraicIndependent.{u}
  have hEx := Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds.{u}
  have l2 : ValuationRingPreimageHenselian S := StrictHenselianSetting.valuationRingPreimageHenselian_of_localIndEtale hS hReg hEx (h4 k Ω E S hS)
  have l3 : MemScaledHenselizationForLargeExponents S := memScaledHenselizationForLargeExponents_of_coefficientFieldLifts hS l1
  have l4 : ScaledHenselizationPassesDown S := scaledHenselizationPassesDown_of_coefficientFieldLifts hS l1
  have l5 : TowerDerivationsBoundedOnCharts S := towerDerivationsBoundedOnCharts S hS c10
  have d5 : ChartScaledHenselizationIsRegular S := StrictHenselianSetting.chartScaledHenselizationIsRegular_of_regular_and_free hS hReg hEx c7 (hRest k Ω E S hS)
  have dder : DualDerivationsExist S := dualDerivationsExist S hS l1
  have d6 : ResidueDerivationExtension S Ch := residueDerivationExtension_of_coefficientFieldLifts S Ch hS hCh l1
  have p1 : PrincipalPartApproximation S Ch := principalPartApproximation_of_chartScaledHenselizationIsRegular S Ch hS hCh l1 d5 c7 c10
  have b3 : ScaledDerivationIsGood S Ch := scaledDerivationIsGood hS hCh l1 l2 l4 l5 d5 d6 p1 dder c5 c7 c12 cd5
  have q1 : ChartRingContainsAffineRing S Ch := chartRingContainsAffineRing_holds S Ch hS hCh l1 l2 l4 d5 c7 cd5
  have q2 : GaloisClosureChartEtale S Ch := galoisClosureChartEtale_of_extensionFacts S Ch hS hCh l1 l2 l4 d5 c7 (hin k Ω E S Ch hS hCh)
    Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale Algebra.essentiallyEtaleOverNormalIsNormal Algebra.essentiallyEtaleOverRegularIsRegular Algebra.unramifiedOverNormalIsEssentiallyEtale
    Algebra.unramifiedIffLeInertiaField
  exact ⟨l1, l2, l3, l4, l5, d5, d6, dder, p1, b3, q1, q2⟩

end Ledger

end Foliation.Curves.LocalToGlobal
