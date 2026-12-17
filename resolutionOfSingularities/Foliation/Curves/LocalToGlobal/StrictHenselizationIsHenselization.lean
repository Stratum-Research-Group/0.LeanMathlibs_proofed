import Foliation.Curves.LocalToGlobal.OsharpResidueFieldFinite
import Foliation.Curves.LocalToGlobal.EssEtaleOfRegularSameDimension

open IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem Osharp_essentiallyEtale_over_coordinatePolynomialLocalization (hS : S.IsStandard) :
    @Algebra.EssentiallyEtale (coordinatePolynomialLocalization S) S.kummerNormalization _ _ (Subalgebra.inclusion (coordinatePolynomialLocalization_le_Osharp hS)).toRingHom.toAlgebra := by
  haveI := hS.charZero
  haveI hC0 := coordinatePolynomialLocalization_isRegularLocalRing hS
  obtain ⟨hreg, -, hdim⟩ := hS.kummerNormalization_regular
  haveI := hreg
  letI : Algebra (coordinatePolynomialLocalization S) S.kummerNormalization := (Subalgebra.inclusion (coordinatePolynomialLocalization_le_Osharp hS)).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap (coordinatePolynomialLocalization S) S.kummerNormalization) := isLocalHom_coordinatePolynomialLocalization_Osharp hS
  haveI := Osharp_essFiniteType_over_coordinatePolynomialLocalization hS
  haveI hfin : Module.Finite (ResidueField (coordinatePolynomialLocalization S)) (ResidueField S.kummerNormalization) := residueField_Osharp_finite_over_coordinatePolynomialLocalization hS
  haveI : CharZero (ResidueField (coordinatePolynomialLocalization S)) :=
    (RingHom.charZero_iff ((residue (coordinatePolynomialLocalization S)).comp (algebraMap k (coordinatePolynomialLocalization S))).injective).1 inferInstance
  haveI : Algebra.IsAlgebraic (ResidueField (coordinatePolynomialLocalization S)) (ResidueField S.kummerNormalization) := Algebra.IsAlgebraic.of_finite _ _
  have hsep : Algebra.IsSeparable (ResidueField (coordinatePolynomialLocalization S)) (ResidueField S.kummerNormalization) := inferInstance
  have hd : ringKrullDim (coordinatePolynomialLocalization S) = ringKrullDim S.kummerNormalization := by rw [ringKrullDim_coordinatePolynomialLocalization hS, hdim]
  exact essEtaleOfUnramifiedRegularSameDim_holds (coordinatePolynomialLocalization S) S.kummerNormalization hd (map_maximalIdeal_coordinatePolynomialLocalization_Osharp hS) hfin hsep

theorem isHenselizationAt_adjoin_coefficientFieldAndParams_Osh (hS : S.IsStandard) : IsHenselizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.strictHenselization S.residueEvalKernel :=
  isHenselizationAt_adjoin_coefficientFieldAndParams_Osh_of_essentiallyEtale hS (Osharp_essentiallyEtale_over_coordinatePolynomialLocalization hS)

end Foliation.Curves.LocalToGlobal
