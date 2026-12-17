import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.PAdicHahnSeriesFieldSummary
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNeg

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem pAdicHahnSeriesFieldProperties_of_primitive
    (nEU1 : IsWFAddAndFiniteAntidiagonal)
    (nEU2 : IsWFAddSubmonoidClosure)
    (wittP : WittVectorPRegularAndDvdIff.{u})
    (wittSepComplete : WittVectorPAdicSeparatedComplete.{u})
    (wittExp : TeichmullerExpansionExistsUnique.{u})
    (teichAdd : TeichmullerAddDvd.{u})
    (hNullIdealIsIdeal : NullIdealIsIdeal.{u})
    (hSingleSubPMemNullIdeal : SingleSubPMemNullIdeal.{u})
    (hExistsUniqueTeichmuller : ExistsUniqueTeichmullerRepresentative.{u})
    (modelEx : RingModelExists.{u})
    (modelUniq : RingModelSubsingleton.{u})
    (redSupp : SupportReduceSubset.{u})
    (coeff01 : ZeroAndOneEqSingle.{u})
    (singleMul : SingleMulSingle.{u})
    (singleMulCoeff : CoeffSingleMul.{u})
    (l2 : MapIsRingHom.{u})
    (mapInjective : MapInjectiveOfInjective.{u})
    (hCoeffSubOfCoeffEqBelow : CoeffSubOfCoeffEqBelow.{u})
    (hCoeffEqBelowOfSubZero : CoeffEqBelowOfCoeffSubZeroBelow.{u})
    (addLevel : CoeffAddOfCoeffZeroBelow.{u})
    (addLevelp : CoeffAddOfRightCoeffZeroBelow.{u})
    (mulLevel : CoeffMulOfCoeffZeroBelow.{u})
    (suppOps : SupportAddNegMulSubset.{u})
    (addLocal : CoeffAddDependsOnShiftedCoeffs.{u})
    (l3 : OrderLeadingCoeffMulAddOfIsDomain.{u})
    (sphOpenOfClosed : SphericallyCompleteOpenOfClosed.{u})
    (f1 : IsFieldOfField.{u})
    (fModelEx : ExistsNormedFieldStructure.{u})
    (ultra : IsUltrametricDistOfField.{u})
    (resid : ResidueCoeffZeroRingHom.{u})
    (f2 : SphericallyCompleteOfField.{u})
    (algClosedOfSphericallyCompleteDivisible : IsAlgClosedOfSphericallyCompleteDivisible.{u})
    (f3 : IsAlgClosedOfIsAlgClosed.{u})
    (subRing : ExistsSubringCoeffSupportSet.{u})
    (subField : ExistsSubfieldCoeffSupportSet.{u})
    (hSubfieldSphericallyComplete : SubfieldSphericallyComplete.{u})
    (hSubfieldAlgClosed : SubfieldIsAlgClosed.{u})
    (subVal : SingleMemAndOrderLeadingCoeffMem.{u})
    (normMap : NormMapEqAndMapSingle.{u})
    (hMemIffInvariantUnderAut : MemIffInvariantUnderAutOver.{u})
    (f5 : ExistsNearestTruncOfNotMem.{u})
    (truncNorm : NormSubLeIffTruncEq.{u})
    (secEx : ExistsValuationSection.{u})
    (b1 : ExistsEmbeddingExtendingMatchedSubring.{u})
    (diagZ : IntCastMatched.{u})
    (matchedIso : IsometryOfIsMatchedPair.{u})
    (secOf : ExistsSectionOfIsometricEmbedding.{u})
    (resAC : IsAlgClosedResidueField.{u})
    (valDiv : ValuesDivisible.{u})
    (valExt : ValuationExtendsToAlgebraicClosure.{u})
    (abhVal : AbhyankarValueGroupFinite.{u})
    (abhRes : AbhyankarResidueAlgebraic.{u})
    (indepOver : ExistsAlgebraicIndependentOver.{u})
    (hIsometricEmbeddingFiniteTrdeg : ExistsIsometricEmbeddingOfFiniteTranscendence.{u})
    (hIsometricEquivOfNearIdentity : ExistsRingEquivExtendingNearIdentity.{u} → ExistsIsometricRingEquivExtending.{u})
    (gaussIndep : GaussNormLeOfAlgebraicIndependent.{u})
    (lcFinite : LeadingCoeffsAlgebraicOverFinite.{u})
    (move : ExistsRingEquivExtendingNearIdentity.{u} → ExistsRingEquivMapsToOfCoeffAgree.{u})
    (hTwistIsRingHom : TwistIsRingHom.{u})
    (hValuationSubringPerfect : ValuationSubringPerfect.{u})
    (hIsUnitIffCoeffZeroIsUnit : IsUnitIffCoeffZeroIsUnit.{u})
    (hExistsLimitOfCoeffStationary : ExistsLimitOfCoeffStationary.{u})
    (hExistsUniqueRootHensel : ExistsUniqueRootHensel.{u})
    (hMapPreservesOrderAndSingle : MapPreservesOrderAndSingle.{u})
    (hNormPrimeMulLt : NormPrimeMulLt.{u}) : PAdicHahnSeriesFieldProperties.{u} where
  wfAddFiniteAntidiagonal := nEU1
  wfAddSubmonoidClosure := nEU2
  wittP := wittP
  wittSepComplete := wittSepComplete
  wittExp := wittExp
  teichAdd := teichAdd
  nullIdealIsIdeal := hNullIdealIsIdeal
  singleSubPMemNullIdeal := hSingleSubPMemNullIdeal
  existsUniqueTeichmullerRep := hExistsUniqueTeichmuller
  modelEx := modelEx
  modelUniq := modelUniq
  redSupp := redSupp
  coeff01 := coeff01
  singleMul := singleMul
  singleMulCoeff := singleMulCoeff
  mapIsRingHom := l2
  mapInjectiveOfInjective := mapInjective
  coeffSubOfCoeffEqBelow := hCoeffSubOfCoeffEqBelow
  coeffEqBelowOfSubZero := hCoeffEqBelowOfSubZero
  addLevel := addLevel
  addLevelp := addLevelp
  mulLevel := mulLevel
  suppOps := suppOps
  addLocal := addLocal
  l3 := l3
  sphOpenOfClosed := sphOpenOfClosed
  f1 := f1
  fModelEx := fModelEx
  ultra := ultra
  resid := resid
  f2 := f2
  algClosedOfSphCompleteDiv := algClosedOfSphericallyCompleteDivisible
  f3 := f3
  subRing := subRing
  subField := subField
  subfieldSphericallyComplete := hSubfieldSphericallyComplete
  subfieldIsAlgClosed := hSubfieldAlgClosed
  subVal := subVal
  normMap := normMap
  memIffInvariantUnderAut := hMemIffInvariantUnderAut
  f5 := f5
  truncNorm := truncNorm
  secEx := secEx
  b1 := b1
  diagZ := diagZ
  matchedIso := matchedIso
  secOf := secOf
  resAC := resAC
  valDiv := valDiv
  valExt := valExt
  abhVal := abhVal
  abhRes := abhRes
  indepOver := indepOver
  existsIsometricEmbedding := hIsometricEmbeddingFiniteTrdeg
  isometricEquivOfNearIdentity := hIsometricEquivOfNearIdentity
  gaussIndep := gaussIndep
  lcFinite := lcFinite
  move := move
  frobenius_twist := hTwistIsRingHom
  valuationSubringPerfect := hValuationSubringPerfect
  isUnitIffCoeffZeroIsUnit := hIsUnitIffCoeffZeroIsUnit
  existsLimitOfCoeffStationary := hExistsLimitOfCoeffStationary
  existsUniqueRootHensel := hExistsUniqueRootHensel
  mapPreservesOrderAndSingle := hMapPreservesOrderAndSingle
  normPrimeMulLt := hNormPrimeMulLt
  teichmullerNormCoeffZero := coeffZero_of_zeroAndOneEqSingle coeff01
  s_ord_one := ordOne_of_zeroAndOneEqSingle coeff01
  s_coeff_ord_ne_zero := coeffOrderNeZero_of_zeroAndOneEqSingle coeff01
  s_le_ord_iff := leOrdIff_of_zeroAndOneEqSingle coeff01
  s_lt_ord_iff := ltOrdIff_of_zeroAndOneEqSingle coeff01
  s_ord_mul := ordMul_of_coeffMulOfCoeffZeroBelow coeff01 mulLevel
  s_lc_mul := lcMul_of_coeffMulOfCoeffZeroBelow coeff01 mulLevel
  s_norm_of_ne := normEqExpNegOrd
  s_norm_le_exp_iff := normLeExpIff_of_zeroAndOneEqSingle coeff01
  s_norm_lt_exp_iff := normLtExpIff_of_zeroAndOneEqSingle coeff01
  s_exp_le_norm_of_coeff_ne_zero := expNegLeNormOfCoeffNeZero_of_zeroAndOneEqSingle coeff01
  s_norm_le_one_iff := normLeOneIff_of_zeroAndOneEqSingle coeff01
  s_norm_lt_one_iff := normLtOneIff_of_zeroAndOneEqSingle coeff01
  s_norm_le_of_support := normLeNormOfCoeffEqZeroImp_of_zeroAndOneEqSingle coeff01
  s_norm_single := normSingle_of_zeroAndOneEqSingle coeff01
  s_exists_norm_eq := exists_norm_eq_of_zeroAndOneEqSingle coeff01
  s_norm_C := norm_C_of_zeroAndOneEqSingle coeff01
  s_norm_C_le := norm_C_le_of_zeroAndOneEqSingle coeff01
  s_norm_p := norm_natCast_p_of_singleMulSingle coeff01 singleMul
  s_complete_of_sph := completeSpace_of_sphericallyComplete
  s_C_mul := C_mul_of_singleMulSingle coeff01 singleMul
  s_C_inj := C_injective
  s_C_add := C_add_of_supportAddNegMulSubset coeff01 hCoeffSubOfCoeffEqBelow addLevel suppOps
  s_C_add_norm := C_add_norm_of_C_add coeff01 (C_add_of_supportAddNegMulSubset coeff01 hCoeffSubOfCoeffEqBelow addLevel suppOps)
  s_C_add_false := not_C_add_of_singleMulSingle coeff01 singleMul
  s_coeff_add_false := not_coeff_add_of_singleMulSingle coeff01 singleMul
  s_coeff_neg := coeffNegOfCoeffZeroBelow_of_singleMulSingle coeff01 hCoeffSubOfCoeffEqBelow singleMul singleMulCoeff addLevel mulLevel (C_add_of_supportAddNegMulSubset coeff01 hCoeffSubOfCoeffEqBelow addLevel suppOps)
  s_wC := wittVector_C
  s_char_zero := charZero_of_singleMulSingle coeff01 addLevel singleMul
  s_map_C := map_C
  s_act := existsIsometricActionOfRingEquiv_of_mapIsRingHom coeff01 l2
  s_norm_sub_C_coeff_zero := norm_sub_C_coeff_zero_of_coeffSubOfCoeffEqBelow coeff01 hCoeffSubOfCoeffEqBelow
  s_lc_eq_of_close := normSubLtNormIffOrdEqLcEq_of_coeffSubOfCoeffEqBelow coeff01 hCoeffSubOfCoeffEqBelow hCoeffEqBelowOfSubZero
  s_isClosed_sub := isClosed_sub_of_coeffSubOfCoeffEqBelow coeff01 hCoeffSubOfCoeffEqBelow hCoeffEqBelowOfSubZero

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
