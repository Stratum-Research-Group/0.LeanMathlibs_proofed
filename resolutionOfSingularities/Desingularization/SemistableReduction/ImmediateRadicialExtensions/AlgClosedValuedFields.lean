import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgClosedValuedExistence
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OverconvergentFamily
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TerminalOfUnboundedDerivation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FamilyOfArc
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FrobeniusApproximation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.UniformStabilization
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TateDivision
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.Amalgamation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MaximalImmediateExtension
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.IntegralCoordinateDegree
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.AlgClosedValuedFields
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem forAllAlgClosedValued_existsTerminalOfUnboundedDerivation : ForAllAlgClosedValued k fun Ω _ _ w => ExistsTerminalOfUnboundedDerivation k Ω w := fun Ω _ _ _ w L hL =>
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω w := hL.2.1
  existsTerminalOfUnboundedDerivation_of_isTrivialOnBase hw (ImmediateExtensions.HenselizationPropositions.henselizationSeparableDescent p hw) L hL

include p in
theorem existsFamilyOfArc : ExistsFamilyOfArc k := existsFamilyOfArc_of_pBasis_of_taylorMap (existsAlmostOrthogonalPBasis p) (existsTaylorMapWithHasseBound p)

theorem isometryExtensionProperty_of_isometryExtends (h : UniversalPolydiscs.IsometryExtends.{u}) : IsometryExtension.IsometryExtensionProperty.{u} :=
  fun P _ _ hP => h P ⟨hP.1, hP.2, hP.3⟩

theorem almostInvariantNearPerfectClosure_of_isometryExtends (h : UniversalPolydiscs.IsometryExtends.{u}) : AlmostInvariantNearPerfectClosure k p :=
  almostInvariantNearPerfectClosure_of_frobeniusApprox (fun _ _ _ _ _ hw => ImmediateExtensions.HenselizationPropositions.frobeniusApproxOfStableDiscs p hw) (isometryExtensionProperty_of_isometryExtends h)

end Desingularization.SemistableReduction.AlgClosedValuedFields.AlgClosedValuedFields
