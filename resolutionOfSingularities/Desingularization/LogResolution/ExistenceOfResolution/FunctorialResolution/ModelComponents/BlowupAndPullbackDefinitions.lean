import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BaseDefinitions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BlowupAndPullbackDefinitions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ModelIdealPullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Kf : Type u) [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    (S S' : Scheme.{u}) [IsIntegral S] [IsIntegral S'] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (M' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (g : S' ⟶ S), _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' g →
    (∀ w, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (M'.point w) (M.point (g.base w))) →
  ∀ (I : S.IdealSheafData) (w : S'), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback M.pointSpace (M.idealOfSheaf I) (M'.point w) = M'.idealOfSheaf (I.comap g) (M'.point w)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.NormalizedBlowupOpenInModel (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Y : Scheme.{u}) (JJ : Y.IdealSheafData) (Wm : Scheme.{u}) (m : Wm ⟶ Y), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup m JJ →
  ∀ (V : Scheme.{u}) (ι : V ⟶ Wm) [IsOpenImmersion ι] (ρ : V ⟶ Y), ι ≫ m = ρ →
  ∀ (UB : Y.Opens) [IsIntegral UB] [IsIntegral (ρ ⁻¹ᵁ UB)] (Kf : Type u) [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB) → (∀ x, IsIntegrallyClosed (MB.point x)) → JJ.comap UB.ι ≠ ⊥ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace MV.pointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup MB.pointSpace (MB.idealOfSheaf (JJ.comap UB.ι)))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BlowupAndPullbackDefinitions
