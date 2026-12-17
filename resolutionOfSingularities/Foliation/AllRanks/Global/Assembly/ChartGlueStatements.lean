import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

def IntegralClosureFractionField : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K) (A : Subalgebra k K) (f : K) (L : IntermediateField k E),
    IsGoodKummerChart K F AX π A1 A f L →
    ∀ z ∈ L, ∃ a ∈ integralClosureInField K A L, ∃ b ∈ integralClosureInField K A L, b ≠ 0 ∧ z = a / b

def IntegralClosureGaloisStable : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K) (A : Subalgebra k K) (f : K) (L : IntermediateField k E),
    IsGoodKummerChart K F AX π A1 A f L → IsAutomorphismStable K (integralClosureInField K A L)

def IntegralClosureSmoothOffDivisor : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K), CompleteSmoothModelHypotheses K F AX π → ModelDominates k A1 AX → IsIsoOffVanishingLocus π A1 AX →
  ∀ (A : Subalgebra k K) (f : K) (L : IntermediateField k E), IsGoodKummerChart K F AX π A1 A f L →
  ∀ (hf : ((f : K) : E) ∈ integralClosureInField K A L) (Pr : Ideal (integralClosureInField K A L)), Pr.IsPrime →
    (⟨_, hf⟩ : integralClosureInField K A L) ∉ Pr →
    ∃ g : integralClosureInField K A L, g ∉ Pr ∧ Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (g : E))

def intersectionInclusion {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) (B : Subalgebra k E) :
    interSubfield K B →+* B where
  toFun a := ⟨((a : K) : E), a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def DominatesVanishingLocusIffEquationMemPrime : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (A1 : Fin s1 → Subalgebra k K), CompleteSmoothModelHypotheses K F AX π → IsCompleteModel k A1 → ModelDominates k A1 AX →
  ∀ (A : Subalgebra k K) (f : K) (L : IntermediateField k E), IsGoodKummerChart K F AX π A1 A f L →
  ∀ (Bq : Subalgebra k E), integralClosureInField K A L ≤ Bq → Bq ≤ L.toSubalgebra → IsAutomorphismStable K Bq →
    (∀ z ∈ L, ∃ a ∈ Bq, ∃ b ∈ Bq, b ≠ 0 ∧ z = a / b) →
  ∀ q : Ideal Bq, q.IsPrime →
    ((∃ R₀ : Subalgebra k K, IsLocalRingOfModel k AX R₀ ∧ (1 : K) ∉ π R₀ ∧
        RingDominates (R₀ : Set K) (localizationSet k (interSubfield K Bq) (q.comap (intersectionInclusion K Bq)))) ↔
      ∃ a ∈ q, (a : E) = ((f : K) : E))

end Foliation.AllRanks.Global.Assembly
