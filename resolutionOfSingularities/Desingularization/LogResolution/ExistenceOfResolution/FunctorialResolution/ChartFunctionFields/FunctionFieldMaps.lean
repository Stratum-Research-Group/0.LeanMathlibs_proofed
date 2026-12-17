import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.FractionsAtGenericPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.QuotientEquivalence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelTransport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafLocalGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.FunctionFieldMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]

variable (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
  (MA : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (Spec (CommRingCat.of A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.functionFieldRingHom : S.functionField →+* (Spec (CommRingCat.of A)).functionField :=
  (RingEquiv.ofBijective MA.φ MA.bij).symm.toRingHom.comp M.φ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.functionFieldHom : S.functionField ⟶ (Spec (CommRingCat.of A)).functionField :=
  ConcreteCategory.ofHom (C := CommRingCat) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.functionFieldRingHom A M MA)

end

section
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
  (MA : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (Spec (CommRingCat.of A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.isGermInjectiveAt_spec (z : Spec (CommRingCat.of A)) : (Spec (CommRingCat.of A)).IsGermInjectiveAt z := by
  refine Scheme.IsGermInjective.Spec (fun I hI => ⟨1, fun h => hI.ne_top ((Ideal.eq_top_iff_one I).2 h),
    fun x y hxy hy => ⟨0, ?_⟩⟩) z
  have hy0 : y ≠ 0 := fun h => hy (h ▸ I.zero_mem)
  simpa using (mul_eq_zero.1 hxy).resolve_left hy0

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.FunctionFieldMaps
