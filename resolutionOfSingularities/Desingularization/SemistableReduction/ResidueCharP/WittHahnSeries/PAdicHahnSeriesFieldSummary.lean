import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

structure PAdicHahnSeriesFieldProperties : Prop where
  wfAddFiniteAntidiagonal : IsWFAddAndFiniteAntidiagonal
  wfAddSubmonoidClosure : IsWFAddSubmonoidClosure
  wittP : WittVectorPRegularAndDvdIff.{u}
  wittSepComplete : WittVectorPAdicSeparatedComplete.{u}
  wittExp : TeichmullerExpansionExistsUnique.{u}
  teichAdd : TeichmullerAddDvd.{u}
  nullIdealIsIdeal : NullIdealIsIdeal.{u}
  singleSubPMemNullIdeal : SingleSubPMemNullIdeal.{u}
  existsUniqueTeichmullerRep : ExistsUniqueTeichmullerRepresentative.{u}
  modelEx : RingModelExists.{u}
  modelUniq : RingModelSubsingleton.{u}
  redSupp : SupportReduceSubset.{u}
  coeff01 : ZeroAndOneEqSingle.{u}
  singleMul : SingleMulSingle.{u}
  singleMulCoeff : CoeffSingleMul.{u}
  mapIsRingHom : MapIsRingHom.{u}
  mapInjectiveOfInjective : MapInjectiveOfInjective.{u}
  coeffSubOfCoeffEqBelow : CoeffSubOfCoeffEqBelow.{u}
  coeffEqBelowOfSubZero : CoeffEqBelowOfCoeffSubZeroBelow.{u}
  addLevel : CoeffAddOfCoeffZeroBelow.{u}
  addLevelp : CoeffAddOfRightCoeffZeroBelow.{u}
  mulLevel : CoeffMulOfCoeffZeroBelow.{u}
  suppOps : SupportAddNegMulSubset.{u}
  addLocal : CoeffAddDependsOnShiftedCoeffs.{u}
  l3 : OrderLeadingCoeffMulAddOfIsDomain.{u}
  sphOpenOfClosed : SphericallyCompleteOpenOfClosed.{u}
  f1 : IsFieldOfField.{u}
  fModelEx : ExistsNormedFieldStructure.{u}
  ultra : IsUltrametricDistOfField.{u}
  resid : ResidueCoeffZeroRingHom.{u}
  f2 : SphericallyCompleteOfField.{u}
  algClosedOfSphCompleteDiv : IsAlgClosedOfSphericallyCompleteDivisible.{u}
  f3 : IsAlgClosedOfIsAlgClosed.{u}
  subRing : ExistsSubringCoeffSupportSet.{u}
  subField : ExistsSubfieldCoeffSupportSet.{u}
  subfieldSphericallyComplete : SubfieldSphericallyComplete.{u}
  subfieldIsAlgClosed : SubfieldIsAlgClosed.{u}
  subVal : SingleMemAndOrderLeadingCoeffMem.{u}
  normMap : NormMapEqAndMapSingle.{u}
  memIffInvariantUnderAut : MemIffInvariantUnderAutOver.{u}
  f5 : ExistsNearestTruncOfNotMem.{u}
  truncNorm : NormSubLeIffTruncEq.{u}
  secEx : ExistsValuationSection.{u}
  b1 : ExistsEmbeddingExtendingMatchedSubring.{u}
  diagZ : IntCastMatched.{u}
  matchedIso : IsometryOfIsMatchedPair.{u}
  secOf : ExistsSectionOfIsometricEmbedding.{u}
  resAC : IsAlgClosedResidueField.{u}
  valDiv : ValuesDivisible.{u}
  valExt : ValuationExtendsToAlgebraicClosure.{u}
  abhVal : AbhyankarValueGroupFinite.{u}
  abhRes : AbhyankarResidueAlgebraic.{u}
  indepOver : ExistsAlgebraicIndependentOver.{u}
  existsIsometricEmbedding : ExistsIsometricEmbeddingOfFiniteTranscendence.{u}
  isometricEquivOfNearIdentity : ExistsRingEquivExtendingNearIdentity.{u} → ExistsIsometricRingEquivExtending.{u}
  gaussIndep : GaussNormLeOfAlgebraicIndependent.{u}
  lcFinite : LeadingCoeffsAlgebraicOverFinite.{u}
  move : ExistsRingEquivExtendingNearIdentity.{u} → ExistsRingEquivMapsToOfCoeffAgree.{u}
  frobenius_twist : TwistIsRingHom.{u}
  valuationSubringPerfect : ValuationSubringPerfect.{u}
  isUnitIffCoeffZeroIsUnit : IsUnitIffCoeffZeroIsUnit.{u}
  existsLimitOfCoeffStationary : ExistsLimitOfCoeffStationary.{u}
  existsUniqueRootHensel : ExistsUniqueRootHensel.{u}
  mapPreservesOrderAndSingle : MapPreservesOrderAndSingle.{u}
  normPrimeMulLt : NormPrimeMulLt.{u}
  teichmullerNormCoeffZero : TeichmullerNormProperties.CoeffZero.{u}
  s_ord_one : TeichmullerNormProperties.OrdOne.{u}
  s_coeff_ord_ne_zero : TeichmullerNormProperties.CoeffOrderNeZero.{u}
  s_le_ord_iff : TeichmullerNormProperties.LeOrdIff.{u}
  s_lt_ord_iff : TeichmullerNormProperties.LtOrdIff.{u}
  s_ord_mul : TeichmullerNormProperties.OrdMul.{u}
  s_lc_mul : TeichmullerNormProperties.LcMul.{u}
  s_norm_of_ne : TeichmullerNormProperties.NormEqExpNegOrd.{u}
  s_norm_le_exp_iff : TeichmullerNormProperties.NormLeExpIff.{u}
  s_norm_lt_exp_iff : TeichmullerNormProperties.NormLtExpIff.{u}
  s_exp_le_norm_of_coeff_ne_zero : TeichmullerNormProperties.ExpNegLeNormOfCoeffNeZero.{u}
  s_norm_le_one_iff : TeichmullerNormProperties.NormLeOneIff.{u}
  s_norm_lt_one_iff : TeichmullerNormProperties.NormLtOneIff.{u}
  s_norm_le_of_support : TeichmullerNormProperties.NormLeNormOfCoeffEqZeroImp.{u}
  s_norm_single : TeichmullerNormProperties.NormSingle.{u}
  s_exists_norm_eq : TeichmullerNormProperties.ExistsNormEq.{u}
  s_norm_C : TeichmullerNormProperties.NormTeichmullerEqOne.{u}
  s_norm_C_le : TeichmullerNormProperties.NormTeichmullerLeOne.{u}
  s_norm_p : TeichmullerNormProperties.NormPrimeEqExpNeg.{u}
  s_complete_of_sph : TeichmullerNormProperties.CompleteSpaceOfSphericallyComplete.{u}
  s_C_mul : TeichmullerNormProperties.TeichmullerMonoidWithZeroHom.{u}
  s_C_inj : TeichmullerNormProperties.TeichmullerInjective.{u}
  s_C_add : TeichmullerNormProperties.TeichmullerAddModHigher.{u}
  s_C_add_norm : TeichmullerNormProperties.NormTeichmullerAddSubLe.{u}
  s_C_add_false : TeichmullerNormProperties.ExistsTeichmullerAddNe.{u}
  s_coeff_add_false : TeichmullerNormProperties.ExistsCoeffAddNe.{u}
  s_coeff_neg : TeichmullerNormProperties.CoeffNegOfCoeffZeroBelow.{u}
  s_wC : TeichmullerNormProperties.ReductionOfConstantTeichmuller.{u}
  s_char_zero : TeichmullerNormProperties.IsCharZero.{u}
  s_map_C : TeichmullerNormProperties.MapTeichmuller.{u}
  s_act : TeichmullerNormProperties.ExistsIsometricActionOfRingEquiv.{u}
  s_norm_sub_C_coeff_zero : TeichmullerNormProperties.NormSubCCoeffZeroLtOne.{u}
  s_lc_eq_of_close : TeichmullerNormProperties.NormSubLtNormIffOrdEqLcEq.{u}
  s_isClosed_sub : TeichmullerNormProperties.IsClosedSubOfAddSubgroupSubring.{u}

theorem PAdicHahnSeriesFieldProperties.completeSpaceOfField (h : PAdicHahnSeriesFieldProperties.{u}) : CompleteSpaceOfField.{u} :=
  completeSpaceOfField_of_sphericallyComplete h.f2 h.s_complete_of_sph

theorem PAdicHahnSeriesFieldProperties.isometricEmbedding_exists (h : PAdicHahnSeriesFieldProperties.{u}) : ExistsIsometricEmbedding.{u} :=
  existsIsometricEmbedding_of_existsValuationSection h.secEx h.b1 h.diagZ h.matchedIso h.resAC h.valDiv

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
