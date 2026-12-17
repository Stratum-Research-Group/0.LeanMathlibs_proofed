import Mathlib
open scoped NNReal TensorProduct
open KaehlerDifferential
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

structure FieldSetting (p : ℕ) {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) : Prop where
  prime : p.Prime
  char0 : CharZero C
  closed : IsAlgClosed C
  ext : ∀ a : C, v (algebraMap C L a) = vC a
  lt : vC (p : C) < 1

@[reducible] noncomputable def integralAlgebra {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (h : ∀ a : C, v (algebraMap C L a) = vC a) : Algebra vC.integer v.integer :=
  ((algebraMap C L).restrict vC.integer v.integer
    (fun a ha => by rw [Valuation.mem_integer_iff] at ha ⊢; rw [h]; exact ha)).toAlgebra

def TorsionComparable (V M : Type*) [CommRing V] [AddCommGroup M] [Module V M] : Prop :=
  ∀ x y : M, x ∈ Submodule.torsion V M → y ∈ Submodule.torsion V M →
    (∃ a : V, x = a • y) ∨ (∃ a : V, y = a • x)

def CompletionComparison {L : Type u} [Field L] (v : Valuation L ℝ≥0) : Prop :=
  TorsionComparable v.integer Ω[v.integer⁄ℤ]

def CompletionComparisonEquiv {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (h : ∀ a : C, v (algebraMap C L a) = vC a) : Prop :=
  letI := integralAlgebra vC v h
  TorsionComparable v.integer (v.integer ⊗[vC.integer] Ω[vC.integer⁄ℤ])

def RegularityCondition (p : ℕ) {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (h : ∀ a : C, v (algebraMap C L a) = vC a) : Prop :=
  letI := integralAlgebra vC v h
  Function.Injective (mapBaseChange ℤ vC.integer v.integer) ∧
  (∀ e : v.integer ⊗[vC.integer] Ω[vC.integer⁄ℤ], ∃ e', e = (p : v.integer) • e') ∧
  Submodule.torsion v.integer Ω[v.integer⁄ℤ] ≤ LinearMap.range (mapBaseChange ℤ vC.integer v.integer)

def TorsionFreeDifferentials {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (h : ∀ a : C, v (algebraMap C L a) = vC a) : Prop :=
  letI := integralAlgebra vC v h
  Submodule.torsion v.integer Ω[v.integer⁄vC.integer] = ⊥

def VanishingFirstHomologyOfQuotient {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (h : ∀ a : C, v (algebraMap C L a) = vC a) : Prop :=
  letI := integralAlgebra vC v h
  ∀ (n : ℕ) (τ : Fin n → v.integer), AlgebraicIndependent C (fun i => (τ i : L)) →
    Subsingleton (Algebra.H1Cotangent (Algebra.adjoin vC.integer (Set.range τ)) v.integer)

def FlatnessCondition (p : ℕ) {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (h : ∀ a : C, v (algebraMap C L a) = vC a) : Prop :=
  letI := integralAlgebra vC v h
  ∀ (π : vC.integer), vC (p : C) ≤ vC π → vC π < 1 → ∀ a : v.integer,
    (∃ ω : Ω[v.integer⁄vC.integer], D vC.integer v.integer a = π • ω) →
    ∃ h b : v.integer, a - h ^ p = algebraMap vC.integer v.integer π * b

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness
