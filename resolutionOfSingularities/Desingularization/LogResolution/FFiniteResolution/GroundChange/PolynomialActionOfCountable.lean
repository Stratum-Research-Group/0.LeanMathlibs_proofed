import Desingularization.LogResolution.FFiniteResolution.GroundChange.DeckTransformPolynomialAction
import Desingularization.LogResolution.AdditivePolynomials.ReductionSpan
import Desingularization.LogResolution.AdditivePolynomials.CurveOfUnwoundFrame
import Desingularization.LogResolution.AdditivePolynomials.ConstantResidueOfCountable
import Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitutionEchelon
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.AnalyticFrames.PolynomialActionCriteria

theorem polyActOfCountable_of_polynomialActionOfStableData {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : ExistsFramedSeriesSettingOfSetting k p) (hC : CountableResiduePointsOfHull k p) (hCG : ExistsCurveOfUnwoundFrame k p) (hG : PolynomialActionOfStableData k p) (hT : Desingularization.LogResolution.DeckTransformations.TensorFrobeniusIsometric k p)
    (hK : Desingularization.LogResolution.DeckTransformations.ResidueClassesConstant k p) (hPt : Desingularization.LogResolution.DeckTransformations.BoundedPointIsConjugateHullPoint k p) : Desingularization.LogResolution.DeckTransformations.PolyActOfCountable k p := by
  intro K P _ _ _ _ _ v G η hvff hth hη hsm n n' j m T F Δ ho hc hw
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hpf : IsPFiniteValued k v := isPFiniteValued_of_settingWithHull T hη hvff
  have hthk : HasBoundedDerivations k v := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.thick_of_finitePBasis k K p v hpf.2.1 hth
  obtain ⟨U, ⟨hF⟩, hA, hCnt⟩ := exists_framedSeriesSetting_builtFrom hU hC hT hK hPt T F hpf hthk hη ho hc
  obtain ⟨J, hJ, hJw⟩ := Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation.exists_span_eq_not_isWound_of_datum U T.toUltrametricSetting F Δ hF hw
  exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.polynomialAction_transfer k K p v
    (hG K P v η j U hη hpf hthk (hCG K P v η j U hη hCnt hA J hJ hJw))

theorem polyActOfCountable_of_residueClassesConstant (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hK : Desingularization.LogResolution.DeckTransformations.ResidueClassesConstant k p) (hPt : Desingularization.LogResolution.DeckTransformations.BoundedPointIsConjugateHullPoint k p) : Desingularization.LogResolution.DeckTransformations.PolyActOfCountable.{u} k p :=
  polyActOfCountable_of_polynomialActionOfStableData (existsFramedSeriesSettingOfSetting_of_existsUniqueTaylorMap Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap) (countableResiduePointsOfHull_of_ringHomUniqueAndDisplaced Desingularization.LogResolution.FiberSystems.ringHomUniqueAndDisplaced Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv)
    (existsCurveOfUnwoundFrame (constantResidueOfCountable_of_tateSubmoduleNormedGenerators tateSubmoduleNormedGenerators) triangularSubstActsOnEchelonBasis) (polynomialActionOfStableData_of_charP k p) Desingularization.LogResolution.DeckTransformations.tensorFrobeniusIsometric hK hPt

theorem polyActOfCountable_zmod_of_boundedPointIsConjugateHullPoint (p : ℕ) [Fact p.Prime] (hPt : Desingularization.LogResolution.DeckTransformations.BoundedPointIsConjugateHullPoint.{u} (ULift.{u} (ZMod p)) p) :
    Desingularization.LogResolution.DeckTransformations.PolyActOfCountable.{u} (ULift.{u} (ZMod p)) p :=
  polyActOfCountable_of_residueClassesConstant (ULift.{u} (ZMod p)) p (Desingularization.LogResolution.DeckTransformations.residueClassesConstant_of_existsReductionRelation (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.existsReductionRelation p)) hPt

theorem polyActOfCountable_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.PolyActOfCountable.{u} (ULift.{u} (ZMod p)) p :=
  polyActOfCountable_zmod_of_boundedPointIsConjugateHullPoint p (boundedPointIsConjugateHullPoint_zmod p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
