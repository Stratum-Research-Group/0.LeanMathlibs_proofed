import Desingularization.LogResolution.IsometricExtensions.HullExistenceCoeffSubfield
import Desingularization.LogResolution.IsometricExtensions.HullExistenceTriviallyValued
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussVariables
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ResidueFieldFiniteOverGauss
universe u
namespace Desingularization.LogResolution.FiberSystems.HullExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem hullExistsOfTriviallyValuedPBasis_of_gaussFieldExists {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hTM : Desingularization.LogResolution.FiberSystems.TensorNormMultiplicative.{u}) (hUE : Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u}) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    (hU : Desingularization.LogResolution.FiberSystems.UnipotentDenseOrbitIsPolynomial.{u} p) (hS : Desingularization.LogResolution.FiberSystems.ImmediateAlgebraicMemClosure.{u} p) (hP3 : Desingularization.LogResolution.FiberSystems.ApproxByPolynomialsOfLeadingForms.{u}) (hF : Desingularization.LogResolution.FiberSystems.FiberSystemBaseChangeAndVolume k p) :
    Desingularization.LogResolution.FiberSystems.HullExistsOfTriviallyValuedPBasis k p :=
  hullExistsOfTriviallyValuedPBasis_of_coeffSubfield (supNormAttainedOfCoeffSubfield_of_gaussFieldExists hGaussField (existsReductionRelation p)) (denseOrbitOfCoeffSubfield_of_gaussFieldExists hGaussField (existsReductionRelation p) hTM hUE hL) (existsReductionGeneratorsOfCoeffSubfield_of_gaussFieldExists hGaussField (existsReductionRelation p) (residueFieldFiniteOverGauss p) hU)
    (existsHullOfCoeffSubfield_of_gaussFieldExists hGaussField (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableDenseModel.existsSeparableDenseModel_normed p) (existsRingPBasisGenerators p) hS hP3) hF

theorem existsHull_of_hullFiberProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hTM : Desingularization.LogResolution.FiberSystems.TensorNormMultiplicative.{u}) (hUE : Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u}) (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    (hU : Desingularization.LogResolution.FiberSystems.UnipotentDenseOrbitIsPolynomial.{u} p) (hS : Desingularization.LogResolution.FiberSystems.ImmediateAlgebraicMemClosure.{u} p) (hP3 : Desingularization.LogResolution.FiberSystems.ApproxByPolynomialsOfLeadingForms.{u}) (hF : Desingularization.LogResolution.FiberSystems.FiberSystemBaseChangeAndVolume k p)
    (hPts : Desingularization.LogResolution.FiberSystems.HullFiberProperties.{u} k) (hBig : Desingularization.LogResolution.FiberSystems.ExistsBigIsometricExtension.{u} k) : Desingularization.LogResolution.DeckTransformations.ExistsHull.{u} k p :=
  Desingularization.LogResolution.FiberSystems.HullFromTriviallyValuedPBasis.existsHull_of_hullExistsOfTriviallyValuedPBasis (hullExistsOfTriviallyValuedPBasis_of_gaussFieldExists hGaussField hTM hUE hL hU hS hP3 hF) hPts hF hBig

end Desingularization.LogResolution.FiberSystems.HullExistence
