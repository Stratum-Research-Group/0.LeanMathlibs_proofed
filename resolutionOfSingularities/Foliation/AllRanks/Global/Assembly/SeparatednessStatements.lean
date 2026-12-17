import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements
import Foliation.Compat.Algebra.SubalgebraSpectrumAxioms

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

def KummerChartsSpread : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (A A' : Subalgebra k K) (L L' : IntermediateField k E), IsAffineChart A → IsAffineChart A' →
    K ≤ L → K ≤ L' → IsKummerRadicalExtension K L → IsKummerRadicalExtension K L' → (integralClosureInField K A L).FG → (integralClosureInField K A' L').FG →
    KummerChartsCompatible K A L A' L' →
  ∀ a a' : K, a ∈ A → a' ∈ A' → a ≠ 0 → a' ≠ 0 → Desingularization.SemistableReduction.BirationalAlgebra.away A a = Desingularization.SemistableReduction.BirationalAlgebra.away A' a' →
    (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')).FG ∧ IsIntegrallyClosed (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) ∧
    IsAutomorphismStable K (integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')) ∧
    ∃ (h₁ : Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) ((a : K) : E) ≤ integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L'))
      (h₂ : Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A' L') ((a' : K) : E) ≤ integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) (L ⊔ L')),
      (Subalgebra.inclusion h₁).toRingHom.Etale ∧ (Subalgebra.inclusion h₂).toRingHom.Etale

def SeparatedWithinKummerChart : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R → ∀ (P : PrincipalizationRule.{u}), IsGoodPrincipalizationRule P →
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ L : IntermediateField k E, K ≤ L → IsKummerRadicalExtension K L →
  ∀ (D : Subalgebra k E) (hD : D.FG), IsIntegrallyClosed D → IsAutomorphismStable K D → D ≤ L.toSubalgebra →
  ∀ f : D, f ≠ 0 → (∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, σ (f : E) = u * f) →
  ∀ O₁ ∈ principalizedResolutionLocalRings R P k D hD f, ∀ O₂ ∈ principalizedResolutionLocalRings R P k D hD f,
  ∀ V : ValuationSubring K, IsValuationRingOver k V →
    RingDominates (interSubfield K O₁ : Set K) (V : Set K) → RingDominates (interSubfield K O₂ : Set K) (V : Set K) →
    interSubfield K O₁ = interSubfield K O₂

end Foliation.AllRanks.Global.Assembly
