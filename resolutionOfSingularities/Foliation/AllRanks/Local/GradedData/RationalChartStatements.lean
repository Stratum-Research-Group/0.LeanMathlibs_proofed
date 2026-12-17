import Foliation.AllRanks.Local.GradedData.GradedSetting
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.AllRanks.Local.GradedData

open Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def IsRationalTypeChart (K : IntermediateField k E) {d N : ℕ} (t : Fin d → E) (κ' : IntermediateField k E) (z : Fin N → E)
    (Pm : Set E) (R : Subalgebra k E) (Kt : IntermediateField k E) : Prop :=
  AlgebraicIndependent k t ∧
  IntermediateField.adjoin k (Set.range t) ≤ κ' ∧
  (∀ x ∈ κ', IsIntegral (IntermediateField.adjoin k (Set.range t)) x) ∧
  (∃ s : Finset E, κ' = IntermediateField.adjoin k ((s : Set E) ∪ Set.range t)) ∧
  AlgebraicIndependent κ' z ∧
  (∀ h ∈ (Algebra.adjoin κ' (Set.range z)).restrictScalars k,
    h ∈ Pm ↔ ∃ c : Fin N → E, (∀ j, c j ∈ (Algebra.adjoin κ' (Set.range z)).restrictScalars k) ∧
      h = ∑ j, c j * z j) ∧
  IsHenselizationAt ((Algebra.adjoin κ' (Set.range z)).restrictScalars k) R Pm ∧
  K ≤ Kt ∧ (∀ x ∈ Kt, IsIntegral K x) ∧ (∃ s : Finset E, Kt = IntermediateField.adjoin k (s : Set E)) ∧
  (∀ x ∈ Kt, ∀ y : E, Polynomial.aeval y (minpoly K x) = 0 → y ∈ Kt) ∧
  (∀ j, t j ∈ Kt) ∧ (∀ j, z j ∈ Kt) ∧
  ∀ x ∈ Kt, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b

noncomputable def polynomialLocalization {d N : ℕ} (t : Fin d → E) (z : Fin N → E) (Pm : Set E) : Subalgebra k E :=
  localizationAt ((Algebra.adjoin (IntermediateField.adjoin k (Set.range t)) (Set.range z)).restrictScalars k) Pm

def chartRingInterField (R : Subalgebra k E) (Kt : IntermediateField k E) : Subalgebra k E := R ⊓ Kt.toSubalgebra

def polynomialIntegralClosure (P : Subalgebra k E) (Kt : IntermediateField k E) : Subalgebra k E where
  carrier := {x | x ∈ Kt ∧ IsIntegral P x}
  mul_mem' := by
    intro a b ha hb
    exact ⟨Kt.mul_mem ha.1 hb.1, ha.2.mul hb.2⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨Kt.add_mem ha.1 hb.1, ha.2.add hb.2⟩
  algebraMap_mem' := by
    intro c
    refine ⟨Kt.algebraMap_mem c, ?_⟩
    have : algebraMap k E c = algebraMap P E (algebraMap k P c) := rfl
    rw [this]; exact isIntegral_algebraMap

def RationalChartIndEtaleOverPolynomial : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E) (d N : ℕ)
    (t : Fin d → E) (κ' : IntermediateField k E) (z : Fin N → E) (Pm : Set E) (R : Subalgebra k E)
    (Kt : IntermediateField k E),
    IsRationalTypeChart K t κ' z Pm R Kt →

    (∃ h : polynomialLocalization (k := k) t z Pm ≤ R,
      @Algebra.LocalIndEtale (polynomialLocalization (k := k) t z Pm) R _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧

    (∀ x ∈ Kt, IsAlgebraic (polynomialLocalization (k := k) t z Pm) x) ∧

    chartRingInterField R Kt = localizationAt (polynomialIntegralClosure (polynomialLocalization (k := k) t z Pm) Kt) {x | x ∈ Pm} ∧
    (∃ h : polynomialLocalization (k := k) t z Pm ≤ chartRingInterField R Kt,
      @Algebra.EssentiallyEtale (polynomialLocalization (k := k) t z Pm) (chartRingInterField R Kt) _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧
    IsRegularLocalRing (chartRingInterField R Kt) ∧
    (∀ j, z j ∈ chartRingInterField R Kt) ∧
    (∀ x : chartRingInterField R Kt, x ∈ Ideal.span {y : chartRingInterField R Kt | ∃ j, (y : E) = z j} ↔
      Statement.CompleteModels.IsNonunitIn ((chartRingInterField R Kt : Subalgebra k E) : Set E) (x : E)) ∧
    (∀ x : R, x ∈ Ideal.span {y : R | ∃ s ∈ chartRingInterField R Kt, (y : E) = s ∧ s ∈ Pm} ↔ (x : E) ∈ Pm) ∧
    ∃ h : chartRingInterField R Kt ≤ R, @Module.FaithfullyFlat (chartRingInterField R Kt) R _ _
      (Subalgebra.inclusion h).toRingHom.toAlgebra.toModule

def FiniteOrderInertiaFixingParametersTrivial : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (S : Subalgebra k E) (Kt : IntermediateField k E)
    (N : ℕ) (z : Fin N → E) (Fix : Finset (Fin N)),
    IsRegularLocalRing S → (S : Set E) ⊆ Kt → (∀ x ∈ Kt, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) →
    (∀ j, z j ∈ S) →
    (∀ x : S, x ∈ Ideal.span {y : S | ∃ j, (y : E) = z j} ↔
      Statement.CompleteModels.IsNonunitIn ((S : Subalgebra k E) : Set E) (x : E)) →
    ∀ σ : Kt ≃ₐ[k] Kt, (∃ n : ℕ, 0 < n ∧ σ ^ n = 1) →
      (∀ x : Kt, (x : E) ∈ S → ((σ x : Kt) : E) ∈ S ∧
        Statement.CompleteModels.IsNonunitIn ((S : Subalgebra k E) : Set E) ((σ x : E) - x)) →
      (∀ j ∈ Fix, ∀ hz : z j ∈ Kt, ((σ ⟨z j, hz⟩ : Kt) : E) = z j) →
      (∀ j ∉ Fix, ∀ hz : z j ∈ Kt, ∃ c : Fin N → E, (∀ i, c i ∈ S) ∧
        ((σ ⟨z j, hz⟩ : Kt) : E) - z j = ∑ i, if i ∈ Fix then c i * z i else 0) →
      σ = 1

end Foliation.AllRanks.Local.GradedData
