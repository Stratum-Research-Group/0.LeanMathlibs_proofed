import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.DeformationModelCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.Defs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ModelChartPairExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Y YB : Scheme.{u}) (I : Y.IdealSheafData) (IB : YB.IdealSheafData) (ρ : Y ⟶ YB) (UB : YB.Opens) [IsIntegral UB]
    [IsIntegral (ρ ⁻¹ᵁ UB)] (Kf : Type u) [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf), _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV (ρ ∣_ UB) →
    (∀ x, IsIntegrallyClosed (MB.point x)) → (∀ x, IsIntegrallyClosed (MV.point x)) →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart YB p), IsOpenImmersion χ.c → IsOpenImmersion χB.c →
    IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) → IsDomain (χB.S ⧸ Ideal.span {χB.C.equation p}) →
    Set.range χ.c.base ⊆ ((ρ ⁻¹ᵁ UB : Y.Opens) : Set Y) → Set.range χB.c.base ⊆ (UB : Set YB) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ.c) = (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (IB.comap χB.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χB.C.equation p}) (∏ i, χB.C.coord i ^ χB.C.α i)} : Set _) →
  ∀ (Φ : χB.S →+* χ.S) (f : (χB.S ⧸ Ideal.span {χB.C.equation p}) →+* (χ.S ⧸ Ideal.span {χ.C.equation p})),
    f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ → Spec.map (CommRingCat.ofHom f) ≫ χB.c = χ.c ≫ ρ →
  ∃ (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (σ : χ.S →+* A) (AB : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (σB : χB.S →+* AB),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ MV.pointSpace ∧ Function.Surjective σ ∧ RingHom.ker σ = Ideal.span {χ.C.equation p} ∧
    (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, MV.idealOfSheaf (I.comap (ρ ⁻¹ᵁ UB).ι) R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((σ (∏ i, χ.C.coord i ^ χ.C.α i) : A) : Kf)}) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AB ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec AB ⊆ MB.pointSpace ∧ Function.Surjective σB ∧ RingHom.ker σB = Ideal.span {χB.C.equation p} ∧
    (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec AB, MB.idealOfSheaf (IB.comap UB.ι) R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((σB (∏ i, χB.C.coord i ^ χB.C.α i) : AB) : Kf)}) ∧
    ∀ sB, ((σ (Φ sB) : A) : Kf) = ((σB sB : AB) : Kf)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.Defs
