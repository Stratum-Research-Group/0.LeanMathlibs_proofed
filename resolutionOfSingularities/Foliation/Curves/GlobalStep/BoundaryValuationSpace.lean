import Foliation.Curves.GlobalStep.BoundaryValuationSpaceCompact
import Foliation.Curves.GlobalStep.BoundaryValuationTubes
import Foliation.Curves.GlobalStep.PiecewiseRationalLattice

namespace Foliation.Curves.GlobalStep

universe u

theorem bModelIsModelDominatesBoth : BModelIsModelDominatesBoth.{u} := FrameOfVariety.bModelIsModelDominatesBoth

theorem idealValueContinuousOnCompactSpace : IdealValueContinuousOnCompactSpace.{u} := FrameOfVariety.idealValueContinuousOnCompactSpace

theorem uniqueCentreOnBModel : UniqueCentreOnBModel.{u} := FrameOfVariety.uniqueCentreOnBModel

theorem tubeOpenClosedAndPreimage : TubeOpenClosedAndPreimage.{u} := FrameOfVariety.tubeOpenClosedAndPreimage

theorem rationalFunctionsContinuousBounded : RationalFunctionsContinuousBounded.{u} := FrameOfVariety.rationalFunctionsContinuousBounded

theorem rationalFunctionLatticeDense : RationalFunctionLatticeDense.{u} := FrameOfVariety.rationalFunctionLatticeDense

end Foliation.Curves.GlobalStep
