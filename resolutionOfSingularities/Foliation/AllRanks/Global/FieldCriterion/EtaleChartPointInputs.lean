import Foliation.AllRanks.Global.FieldCriterion.Statements

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

def EtaleChartPrimeLiesOverPoint : Prop :=
  ∀ (Y : Model k K) (CS : Stages.ChartFamily k E), Stages.CoversCoarse K Y CS →
  ∀ B : Subalgebra k E, Stages.IsEtaleChart K CS B → ∀ P : Ideal B, P.IsPrime → ∃ R ∈ Y, Stages.LiesOverPoint K B P R

def EtaleChartLocalIsNormalizationLocal : Prop :=
  IsNormalVariety X → ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) →
  ∀ (CS : Stages.ChartFamily k E), Stages.ChartsQuasiFiniteSeparated K Y CS → (∀ c, ∀ a : K, (a : E) ∈ Stages.fracE (CS.chart c)) →
  ∀ B : Subalgebra k E, Stages.IsEtaleChart K CS B → ∀ P : Ideal B, P.IsPrime → ∀ R ∈ Y, Stages.LiesOverPoint K B P R →
    ∃ M : Ideal (Stages.integralClosureIn K R (IntermediateField.adjoin k (B : Set E))), M.IsMaximal ∧
      Stages.locE B P = Stages.locE (Stages.integralClosureIn K R (IntermediateField.adjoin k (B : Set E))) M

def PointBelowClosedPointIsClosed : Prop :=
  IsNormalVariety X → ∀ (Y : Model k K) (c : IdealSheaf k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) → IsCoherentIdeal Y c →
  ∀ y' y : Subalgebra k K, IsClosedPointIn (normalizedBlowup Y c) y' → y ∈ Y → Dominates y' y → IsClosedPointIn Y y

def NormalizationLocalAfterConjugateEtale : Prop :=
  IsNormalVariety X → ∀ (Y : Model k K), (∃ W, IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Y W) → ∀ y' ∈ Y,
  ∀ (C : Subalgebra k E) (P : Ideal C), Stages.IsNormalDomE C → P.IsPrime → Stages.LiesOverPoint K C P y' →
    (∃ M : Ideal (Stages.integralClosureIn K y' (IntermediateField.adjoin k (C : Set E))), M.IsMaximal ∧
      Stages.locE C P = Stages.locE (Stages.integralClosureIn K y' (IntermediateField.adjoin k (C : Set E))) M) →
  ∀ (σ : E ≃ₐ[K] E) (B'' : Subalgebra k E) (Q'' : Ideal B''), Stages.autImage K σ C ≤ B'' → Stages.IsNormalDomE B'' →
    Q''.IsPrime → (∀ c : C, (σ (c : E) ∈ Stages.idealSet Q'' ↔ c ∈ P)) →
    Stages.IsEtaleOverAt (Stages.autImage K σ C) B'' (Stages.idealSet Q'') →
  ∃ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), B'' ≤ B₁ ∧ Stages.IsNormalDomE B₁ ∧ Q₁.IsPrime ∧
    Stages.idealSet Q₁ ∩ (B'' : Set E) = Stages.idealSet Q'' ∧ Stages.IsEtaleOverAt B'' B₁ (Stages.idealSet Q₁) ∧
    (∃ M : Ideal (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))), M.IsMaximal ∧
      Stages.locE B₁ Q₁ = Stages.locE (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))) M) ∧
    ∃ (A₀ : Subalgebra k K) (C₀ : Subalgebra k E), IsAffineChart A₀ ∧ spec A₀ ⊆ Y ∧ y' ∈ spec A₀ ∧
      Statement.mapToExtension K A₀ ≤ C₀ ∧ (∀ c ∈ C₀, IsIntegral (Statement.mapToExtension K A₀) c) ∧ C₀ ≤ B₁ ∧ Stages.IsEtaleOverAt C₀ B₁ (Stages.idealSet Q₁) ∧
      InvariantIdeals.fractionFieldIn C₀ ≤ InvariantIdeals.fractionFieldIn (Stages.autImage K σ C)

end Foliation.AllRanks.Global.FieldCriterion
