import Mathlib
import Foliation.AllRanks.Global.Stages.ValuationExtensionStatement
import Foliation.AllRanks.Global.Stages.StageSystemAssembly

universe u

namespace Foliation.AllRanks.Global.Stages

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution

def ExistsFibrePrimeOverCentres : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E], CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (R : Subalgebra k K) [IsLocalRing R], IsIntegrallyClosed R → IsFractionRing R K →
  ∀ (B B' : Subalgebra k E),
    (∀ x : K, (x : E) ∈ IntermediateField.adjoin k (B : Set E)) →
    (∀ x : K, (x : E) ∈ IntermediateField.adjoin k (B' : Set E)) →
    FiniteDimensional K (IntermediateField.adjoin K (B : Set E)) →
    FiniteDimensional K (IntermediateField.adjoin K (B' : Set E)) →
  ∀ (Q : Ideal B) (Q' : Ideal B'), Q.IsPrime → Q'.IsPrime →
  ∀ (M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (B : Set E))))
    (M' : Ideal (integralClosureIn K R (IntermediateField.adjoin k (B' : Set E)))), M.IsMaximal → M'.IsMaximal →
    locE B Q = locE _ M → locE B' Q' = locE _ M' →
  ∃ σ : E ≃ₐ[K] E, ∃ P'' : Ideal (fibreProductNormalization K B B' σ), P''.IsPrime ∧
    idealSet P'' ∩ (B : Set E) = idealSet Q ∧ idealSet P'' ∩ (autImage K σ B' : Set E) = σ '' idealSet Q'

def BlowupPointUnderRootChart : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E], CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (Yi : Model k K) (c : IdealSheaf k K) (N' e : ℕ), 0 < N' → 0 < e →
  (∀ R ∈ Yi, IsLocalRing R ∧ IsIntegrallyClosed R ∧ IsFractionRing R K) →
  ∀ {ι : Type} (B : ι → Subalgebra k E) (j : ι → Set E) (Fs : ι → Finset E) (s : ι → E → E),
    (∀ a, ∀ x : K, (x : E) ∈ IntermediateField.adjoin k (B a : Set E)) →
    (∀ a, FiniteDimensional K (IntermediateField.adjoin K (B a : Set E))) →
    (∀ R ∈ Yi, ∃ a, ∃ Q : Ideal (B a), Q.IsPrime ∧ LiesOverPoint K (B a) Q R) →
    (∀ a (Q : Ideal (B a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (B a) Q R →
      ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (B a : Set E))), M.IsMaximal ∧ locE (B a) Q = locE _ M) →
    (∀ a, ∃ I : Ideal (B a), j a = idealSet I) → (∀ a, (Fs a : Set E) ⊆ j a) → (∀ a, j a = spanIn (B a) (Fs a)) →
    (∀ a, ∃ F ∈ Fs a, F ≠ 0) → (∀ a, ∀ F ∈ Fs a, s a F ^ e = F) →
    (∀ a (Q : Ideal (B a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (B a) Q R →
      (∀ f ∈ c R, (f : E) ∈ integralClosureIdeal (locE (B a) Q)
        (((Submodule.span (locE (B a) Q) (j a)) ^ N' : Submodule (locE (B a) Q) E) : Set E)) ∧
      (∀ F ∈ j a, F ^ N' ∈ integralClosureIdeal (locE (B a) Q) ((fun f : K => (f : E)) '' c R))) →
  ∀ R1 ∈ normalizedBlowup Yi c, ∃ a, ∃ F ∈ Fs a, F ≠ 0 ∧ ∃ Q1 : Ideal (rootChart (B a) (j a) F (s a F)), Q1.IsPrime ∧
    LiesOverPoint K (rootChart (B a) (j a) F (s a F)) Q1 R1

def ValuationContainsLastChart : Prop :=
  ∀ {k E : Type u} [Field k] [Field E] [Algebra k E], CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (l : ℕ) (Ys : ℕ → Model k K) (cs : ℕ → IdealSheaf k K),
    (∀ i < l, Ys (i + 1) = normalizedBlowup (Ys i) (cs i)) →
    (∀ i ≤ l, ∀ R ∈ Ys i, IsLocalRing R ∧ IsIntegrallyClosed R ∧ IsFractionRing R K) →
    (∀ i < l, ∀ R ∈ Ys i, ∃ S : Finset K, (∃ f ∈ S, f ≠ 0) ∧ cs i R = spanIn R (S : Set K)) →
  ∀ {ι : Type} (B : ι → Subalgebra k E),
    (∀ a, ∀ x : K, (x : E) ∈ IntermediateField.adjoin k (B a : Set E)) →
    (∀ a, FiniteDimensional K (IntermediateField.adjoin K (B a : Set E))) →
    (∀ R ∈ Ys l, ∃ a, ∃ Q : Ideal (B a), Q.IsPrime ∧ LiesOverPoint K (B a) Q R) →
    (∀ a (Q : Ideal (B a)), Q.IsPrime → ∀ R ∈ Ys l, LiesOverPoint K (B a) Q R →
      ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (B a : Set E))), M.IsMaximal ∧ locE (B a) Q = locE _ M) →
  ∀ W : ValuationSubring E, (∃ R ∈ Ys 0, (∀ x ∈ R, ((x : K) : E) ∈ W) ∧ (∀ x ∈ nonUnits R, ((x : K) : E) ∈ W.nonunits)) →
    ∃ a, ∃ σ : E ≃ₐ[K] E, ∀ x ∈ autImage K σ (B a), x ∈ W

end Foliation.AllRanks.Global.Stages
