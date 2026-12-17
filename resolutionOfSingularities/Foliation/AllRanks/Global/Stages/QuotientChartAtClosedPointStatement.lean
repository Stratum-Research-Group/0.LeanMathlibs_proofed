import Foliation.AllRanks.Global.Stages.EtaleOffExceptionalLocus

noncomputable section

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages FieldCriterion

def QuotientChartAtClosedPointOfChart (k E : Type u) [Field k] [Field E] [Algebra k E] : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (X : Model k K) (π : IdealSheaf k K) (W Yl : Model k K), IsNormalVariety W → Yl ⊆ W →
  ∀ (Cs : ChartFamily k E) (a : Cs.ι), IsNormalDomE (Cs.chart a) → (∀ y : K, (y : E) ∈ fracE (Cs.chart a)) →
    (∀ Q : Ideal (Cs.chart a), Q.IsPrime → PrimeOffZ K X π (Cs.chart a) Q → EtaleOverCoarseAt K Yl (Cs.chart a) (idealSet Q)) →
    (∀ σ : E ≃ₐ[K] E, ∀ P'' : Ideal (fibreProductNormalization K (Cs.chart a) (Cs.chart a) σ), P''.IsPrime →
      IsEtaleOverAt (Cs.chart a) (fibreProductNormalization K (Cs.chart a) (Cs.chart a) σ) (idealSet P'')) →
    (∀ (C : Subalgebra k E) (hC : Cs.chart a ≤ C) (Q' : Ideal C), Q'.IsPrime → PrimeOffZ K X π C Q' →
      PrimeOffZ K X π (Cs.chart a) (Q'.comap (Subalgebra.inclusion hC))) →
  ∀ x : Subalgebra k K, x ∈ Yl → (∀ R ∈ Yl, R ≤ x → R = x) →
  ∀ A0 : Subalgebra k K, IsAffineChart A0 → spec A0 ⊆ Yl → x ∈ spec A0 →
  ∀ Q : Ideal (Cs.chart a), Q.IsPrime → LiesOverPoint K (Cs.chart a) Q x →
  ∀ M : Ideal (integralClosureIn K x (IntermediateField.adjoin k (Cs.chart a : Set E))), M.IsMaximal →
    locE (Cs.chart a) Q = locE (integralClosureIn K x (IntermediateField.adjoin k (Cs.chart a : Set E))) M →
    ∃ Bx : Subalgebra k E, ∃ Sx : Subgroup (E ≃ₐ[K] E),
      IsEtaleChart K Cs Bx ∧ (∀ σ ∈ Sx, autImage K σ Bx = Bx) ∧
      (∃! Q : Ideal Bx, Q.IsPrime ∧ LiesOverPoint K Bx Q x) ∧
      (∀ P : Ideal (fixedSubalgebra K Bx Sx), P.IsPrime → EtaleOverCoarseAt K Yl (fixedSubalgebra K Bx Sx) (idealSet P)) ∧
      IsAdmissibleCoverE K X π (fixedSubalgebra K Bx Sx) Bx

end Foliation.AllRanks.Global.Stages.QuotientChart
