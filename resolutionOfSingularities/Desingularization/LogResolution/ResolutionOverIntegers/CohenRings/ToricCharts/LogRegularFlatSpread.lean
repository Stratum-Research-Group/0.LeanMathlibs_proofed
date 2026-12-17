import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPairOfLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPBasisChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricPairFromLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def LogRegularFlatSpread : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A R : Subalgebra Λ K) (πR : Set K),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A → ∀ (C : LogCoordinates R πR) (α : Fin C.r → ℤ) (hα : IsInterior C.Q α),
    unitMonomial C.e α ∈ nonUnitsIn R → (p : K) ∈ spanIn R {unitMonomial C.e α} → (∀ i, algebraMap Λ K (t i) ∈ spanIn R {unitMonomial C.e α}) →
    ∃ s ∈ A, IsUnitIn R s ∧ ∃ (hem : ∀ q ∈ C.Q, unitMonomial C.e q ∈ away A s) (hyA : ∀ i, C.y i ∈ away A s)
      (Rb : Type u) (_ : CommRing Rb) (_ : Algebra (AddMonoidAlgebra κ C.Q) Rb),
      Algebra.FiniteType (AddMonoidAlgebra κ C.Q) Rb ∧ Module.Flat (AddMonoidAlgebra κ C.Q) Rb ∧
      ∃ θ : Rb →+* away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, hem α hα.1⟩ : away A s)},
        Function.Surjective θ ∧
        RingHom.ker θ = Ideal.span {algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single ⟨α, hα.1⟩ 1)} ∧
        (∀ q : C.Q, θ (algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single q 1)) =
          Ideal.Quotient.mk _ ⟨unitMonomial C.e q, hem q q.2⟩) ∧
        (∀ a : Λ, θ (algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single 0 (red a))) =
          algebraMap Λ (away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, hem α hα.1⟩ : away A s)}) a) ∧
        ∃ (z : Ideal Rb) (_ : z.IsPrime) (y' : Fin C.c → Rb),
          (∀ (x : Rb) (b : away A s), θ x = Ideal.Quotient.mk _ b → (x ∈ z ↔ (b : K) ∈ nonUnitsIn R)) ∧
          (∀ i, θ (y' i) = Ideal.Quotient.mk _ ⟨C.y i, hyA i⟩) ∧
          IsRegularLocalRing (Localization.AtPrime z ⧸
            (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := C.Q) κ Rb)).map (algebraMap Rb (Localization.AtPrime z))) ∧
          ringKrullDim (Localization.AtPrime z ⧸
            (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := C.Q) κ Rb)).map (algebraMap Rb (Localization.AtPrime z))) =
            ((C.c : ℕ∞) : WithBot ℕ∞) ∧
          maximalIdeal (Localization.AtPrime z) =
            (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := C.Q) κ Rb)).map (algebraMap Rb (Localization.AtPrime z)) ⊔
              Ideal.span (Set.range fun i => algebraMap Rb (Localization.AtPrime z) (y' i))

end ToricPairFromLogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
