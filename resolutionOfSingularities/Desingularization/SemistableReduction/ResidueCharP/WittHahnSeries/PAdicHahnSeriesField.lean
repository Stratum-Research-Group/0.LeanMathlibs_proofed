import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.FieldPropertiesOfPrimitive
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.WellFoundedSupport
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerExpansion
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerRepresentative
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.PartialSums
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.RingModelInstances
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ReductionArithmetic
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.RingModelExistence
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.MapWittCoeff
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.LowerTranslates
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericallyCompleteOpenBall
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ExpNegOrderNorm
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ResidueAndUltrametric
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AlgClosedOfDivisible
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AlgClosedness
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.CoeffSupportSubring
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericallyCompleteSubfield
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AlgClosedSubfield
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TruncationNorm
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.InvariantsUnderAutomorphisms
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ValuationSection
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.MatchedSubringEmbedding
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.IntCastMatching
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SectionOfIsometricEmbedding
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AlgClosedResidueField
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ValuationExtension
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AbhyankarValueGroup
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AbhyankarResidueField
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AlgebraicIndependenceOver
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.IsometricEmbeddingOfSection
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.IsometricRingEquivExtension
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.GaussNormBound
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.LeadingCoeffAlgebraicity
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SameLeadingTerm
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TwistCoeff
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.PrimeNormAndPerfection
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.NoTermsBelow
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.HenselLemma
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem pAdicHahnSeriesFieldProperties : PAdicHahnSeriesFieldProperties.{u} := by
  have isWFAddFiniteAntidiagonal : IsWFAddAndFiniteAntidiagonal := isWF_add_and_finite_antidiagonal
  have isWFSubmonoidClosure : IsWFAddSubmonoidClosure := isWF_addSubmonoid_closure
  have wittP : WittVectorPRegularAndDvdIff.{u} := wittVector_p_regular_and_dvd_iff
  have wittSepComplete : WittVectorPAdicSeparatedComplete.{u} := wittVector_pAdic_separated_complete
  have wittExp : TeichmullerExpansionExistsUnique.{u} := teichmullerExpansion_existsUnique
  have teichAdd : TeichmullerAddDvd.{u} := teichmuller_add_dvd
  have hNullIdealIsIdeal : NullIdealIsIdeal.{u} := nullIdeal_isIdeal
  have hSingleSubPMemNullIdeal : SingleSubPMemNullIdeal.{u} := single_sub_p_mem_nullIdeal
  have hExistsUniqueTeichmuller : ExistsUniqueTeichmullerRepresentative.{u} := existsUnique_teichmullerRepresentative
  have modelEx : RingModelExists.{u} := ringModel_exists
  have modelUniq : RingModelSubsingleton.{u} := ringModel_subsingleton
  have redSupp : SupportReduceSubset.{u} := supportReduceSubset
  have coeff01 : ZeroAndOneEqSingle.{u} := zero_and_one_eq_single
  have singleMul : SingleMulSingle.{u} := single_mul_single
  have singleMulCoeff : CoeffSingleMul.{u} := coeff_single_mul
  have l2 : MapIsRingHom.{u} := mapIsRingHom_of_wittVectorPRegular wittP
  have l2inj : MapInjectiveOfInjective.{u} := map_injective_of_injective
  have hCoeffSubOfCoeffEqBelow : CoeffSubOfCoeffEqBelow.{u} := coeffSubOfCoeffEqBelow
  have hCoeffEqBelowOfSubZero : CoeffEqBelowOfCoeffSubZeroBelow.{u} := coeffEqBelowOfCoeffSubZeroBelow
  have addLevel : CoeffAddOfCoeffZeroBelow.{u} := coeffAddOfCoeffZeroBelow
  have addLevelp : CoeffAddOfRightCoeffZeroBelow.{u} := coeffAddOfRightCoeffZeroBelow
  have mulLevel : CoeffMulOfCoeffZeroBelow.{u} := coeff_mul_of_coeff_zero_below
  have suppOps : SupportAddNegMulSubset.{u} := support_add_neg_mul_subset
  have addLocal : CoeffAddDependsOnShiftedCoeffs.{u} := coeff_add_depends_on_shifted_coeffs
  have l3 : OrderLeadingCoeffMulAddOfIsDomain.{u} := order_leadingCoeff_mul_add_of_isDomain
  have sphOpenOfClosed : SphericallyCompleteOpenOfClosed.{u} := sphericallyCompleteOpenOfClosed
  have f1 : IsFieldOfField.{u} := isFieldOfField_of_zeroAndOneEqSingle coeff01
  have fModelEx : ExistsNormedFieldStructure.{u} := exists_normedFieldModel
  have ultra : IsUltrametricDistOfField.{u} := isUltrametricDistOfField_of_orderLeadingCoeffMulAdd l3
  have resid : ResidueCoeffZeroRingHom.{u} :=
    residueCoeffZeroRingHom_of_coeffAddMul coeff01 addLevel mulLevel (normLeOneIff_of_zeroAndOneEqSingle coeff01) (normLtOneIff_of_zeroAndOneEqSingle coeff01)
  have truncNorm : NormSubLeIffTruncEq.{u} := _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.normSubLeIffTruncEq_of_coeffSub hCoeffSubOfCoeffEqBelow
  have f2 : SphericallyCompleteOfField.{u} := sphericallyCompleteOfField_of_normSubLeIffTruncEq ultra truncNorm
  have f3div : IsAlgClosedOfSphericallyCompleteDivisible.{u} := isAlgClosedOfSphericallyCompleteDivisible
  have f3 : IsAlgClosedOfIsAlgClosed.{u} :=
    isAlgClosedOfIsAlgClosed_of_divisible f3div f2 ultra resid (exists_norm_eq_of_zeroAndOneEqSingle coeff01) (norm_C_le_of_zeroAndOneEqSingle coeff01)
  have subRing : ExistsSubringCoeffSupportSet.{u} := _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.existsSubringCoeffSupportSet_of_mapIsRingHom l2 l2inj suppOps modelEx
  have subField : ExistsSubfieldCoeffSupportSet.{u} := _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.existsSubfieldCoeffSupportSet_of_existsSubring subRing hCoeffSubOfCoeffEqBelow mulLevel
  have hSubfieldSphericallyComplete : SubfieldSphericallyComplete.{u} := _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.subfieldSphericallyComplete_of_sphericallyComplete f2 hCoeffSubOfCoeffEqBelow ultra sphOpenOfClosed
  have hSubfieldIsAlgClosed : SubfieldIsAlgClosed.{u} := _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.subfieldIsAlgClosed_of_isAlgClosedOfDivisible f3div hSubfieldSphericallyComplete ultra resid
  have subVal : SingleMemAndOrderLeadingCoeffMem.{u} := _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.singleMemAndOrderLeadingCoeffMem
  have normMap : NormMapEqAndMapSingle.{u} := _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.normMapEqAndMapSingle
  have memIffInvariantUnderAut : MemIffInvariantUnderAutOver.{u} := _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.memIffInvariantUnderAutOver
  have f5 : ExistsNearestTruncOfNotMem.{u} := _root_.Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.existsNearestTruncOfNotMem_of_coeffSub hCoeffSubOfCoeffEqBelow
  have secEx : ExistsValuationSection.{u} := existsValuationSection
  have b1 : ExistsEmbeddingExtendingMatchedSubring.{u} :=
    existsEmbeddingExtendingMatchedSubring_of_series_properties subField (subfieldIsAlgClosedSphericallyComplete_of_isAlgClosed hSubfieldSphericallyComplete hSubfieldIsAlgClosed) ultra coeff01 addLevel l3 (normLtExpIff_of_zeroAndOneEqSingle coeff01)
  have hIntCastMatched : IntCastMatched.{u} := intCastMatched_of_existsSubringCoeffSupportSet coeff01 singleMul l3 ultra resid subRing
  have matchedIso : IsometryOfIsMatchedPair.{u} := isometryOfIsMatchedPair_of_zeroAndOneEqSingle coeff01
  have secOf : ExistsSectionOfIsometricEmbedding.{u} := existsSectionOfIsometricEmbedding_of_singleMulSingle coeff01 singleMul l3
  have resAC : IsAlgClosedResidueField.{u} := isAlgClosedResidueField
  have valDiv : ValuesDivisible.{u} := valuesDivisible
  have valExt : ValuationExtendsToAlgebraicClosure.{u} := valuationExtendsToAlgebraicClosure
  have abhVal : AbhyankarValueGroupFinite.{u} := abhyankarValueGroupFinite
  have abhRes : AbhyankarResidueAlgebraic.{u} := abhyankarResidueAlgebraic
  have indepOver : ExistsAlgebraicIndependentOver.{u} := existsAlgebraicIndependentOver
  have existsIsometricEmbedding : ExistsIsometricEmbeddingOfFiniteTranscendence.{u} := existsIsometricEmbedding_of_valuationSection b1 secEx abhRes valExt
  have tw : TwistIsRingHom.{u} := twistIsRingHom
  have hIsometricEquivOfNearIdentity : ExistsRingEquivExtendingNearIdentity.{u} → ExistsIsometricRingEquivExtending.{u} := fun hRingEquivExtendingNearIdentity =>
    exists_isometric_ringEquiv_extending_of_coeffZeroRingHom abhRes ultra resid coeff01 (lcMul_of_coeffMulOfCoeffZeroBelow coeff01 mulLevel)
      (coeffOrderNeZero_of_zeroAndOneEqSingle coeff01) l2 tw hRingEquivExtendingNearIdentity f2 f3 (normSubLtNormIffOrdEqLcEq_of_coeffSubOfCoeffEqBelow coeff01 hCoeffSubOfCoeffEqBelow hCoeffEqBelowOfSubZero)
      (norm_natCast_p_of_singleMulSingle coeff01 singleMul)
  have gaussIndep : GaussNormLeOfAlgebraicIndependent.{u} :=
    gaussNormLeOfAlgebraicIndependent_of_singleMul addLevel coeff01 singleMul singleMulCoeff (coeffOrderNeZero_of_zeroAndOneEqSingle coeff01)
      (expNegLeNormOfCoeffNeZero_of_zeroAndOneEqSingle coeff01)
  have lcFinite : LeadingCoeffsAlgebraicOverFinite.{u} :=
    leadingCoeffsAlgebraicOverFinite_of_abhyankar abhVal abhRes ultra resid coeff01 (lcMul_of_coeffMulOfCoeffZeroBelow coeff01 mulLevel)
      (coeffOrderNeZero_of_zeroAndOneEqSingle coeff01)
  have move : ExistsRingEquivExtendingNearIdentity.{u} → ExistsRingEquivMapsToOfCoeffAgree.{u} := fun hRingEquivExtendingNearIdentity =>
    existsRingEquivMapsToOfCoeffAgree_of_nearIdentity hRingEquivExtendingNearIdentity f2 f3 ultra subField hSubfieldIsAlgClosed truncNorm
  have hValuationSubringPerfect : ValuationSubringPerfect.{u} := valuationSubringPerfect
  have hIsUnitIffCoeffZeroIsUnit : IsUnitIffCoeffZeroIsUnit.{u} := isUnitIffCoeffZeroIsUnit_of_coeffAddMul addLevel mulLevel hCoeffSubOfCoeffEqBelow hCoeffEqBelowOfSubZero coeff01
  have existsLimitCoeffStationary : ExistsLimitOfCoeffStationary.{u} := existsLimitOfCoeffStationary
  have hExistsUniqueRootHensel : ExistsUniqueRootHensel.{u} := existsUniqueRootHensel_of_coeffAddMul addLevel mulLevel hCoeffSubOfCoeffEqBelow hCoeffEqBelowOfSubZero coeff01
  have hMapPreservesOrderAndSingle : MapPreservesOrderAndSingle.{u} := mapPreservesOrderAndSingle
  have hNormPrimeMulLt : NormPrimeMulLt.{u} := normPrimeMulLt_of_normPrimeEqExpNeg (norm_natCast_p_of_singleMulSingle coeff01 singleMul)
  exact pAdicHahnSeriesFieldProperties_of_primitive isWFAddFiniteAntidiagonal isWFSubmonoidClosure wittP wittSepComplete wittExp teichAdd hNullIdealIsIdeal hSingleSubPMemNullIdeal hExistsUniqueTeichmuller modelEx
    modelUniq redSupp coeff01 singleMul singleMulCoeff l2 l2inj hCoeffSubOfCoeffEqBelow hCoeffEqBelowOfSubZero addLevel addLevelp
    mulLevel suppOps addLocal l3 sphOpenOfClosed f1 fModelEx ultra resid f2 f3div f3 subRing
    subField hSubfieldSphericallyComplete hSubfieldIsAlgClosed subVal normMap memIffInvariantUnderAut f5 truncNorm secEx b1 hIntCastMatched matchedIso secOf
    resAC valDiv valExt abhVal abhRes indepOver existsIsometricEmbedding hIsometricEquivOfNearIdentity gaussIndep lcFinite move tw
    hValuationSubringPerfect hIsUnitIffCoeffZeroIsUnit existsLimitCoeffStationary hExistsUniqueRootHensel hMapPreservesOrderAndSingle hNormPrimeMulLt

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
