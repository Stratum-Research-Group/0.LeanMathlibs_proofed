import Desingularization.HahnEmbedding.RealHahnSeries
import Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension
open Set Cardinal
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.AbsorbingWords
universe u

def ExistsHahnFieldRealizingValuations : Prop :=
  ∀ (k : Type u) [Field k] (c : Cardinal.{u}), ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ), IsAlgClosed κ ∧
    Cardinal.aleph0 < Cardinal.mk κ ∧ c < Cardinal.mk κ ∧
    ∀ (K : Type u) [Field K] [Algebra k K], Cardinal.mk K < Cardinal.mk κ →
      ∀ v : Valuation K ℝ≥0, (∀ x : k, x ≠ 0 → v (algebraMap k K x) = 1) →
        ∃ P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ f, ‖P f‖₊ = v f

abbrev LargeFieldVariableIndex (c : Cardinal.{u}) : Type u := c.out ⊕ ULift.{u} ℕ

abbrev LargeAlgClosedField (k : Type u) [Field k] (c : Cardinal.{u}) : Type u :=
  AlgebraicClosure (FractionRing (MvPolynomial (Set (LargeFieldVariableIndex c)) k))

noncomputable abbrev algebraLargeAlgClosedField (k : Type u) [Field k] (c : Cardinal.{u}) : Algebra k (LargeAlgClosedField k c) :=
  ((algebraMap (FractionRing (MvPolynomial (Set (LargeFieldVariableIndex c)) k)) (LargeAlgClosedField k c)).comp
    ((algebraMap (MvPolynomial (Set (LargeFieldVariableIndex c)) k) (FractionRing (MvPolynomial (Set (LargeFieldVariableIndex c)) k))).comp
      MvPolynomial.C)).toAlgebra

theorem max_alephZero_lt_mk_largeAlgClosedField (k : Type u) [Field k] (c : Cardinal.{u}) : max c ℵ₀ < #(LargeAlgClosedField k c) := by
  have inj : Function.Injective (fun s : Set (LargeFieldVariableIndex c) =>
      algebraMap (FractionRing (MvPolynomial (Set (LargeFieldVariableIndex c)) k)) (LargeAlgClosedField k c)
        (algebraMap (MvPolynomial (Set (LargeFieldVariableIndex c)) k) (FractionRing (MvPolynomial (Set (LargeFieldVariableIndex c)) k))
          (MvPolynomial.X s))) :=
    (algebraMap (FractionRing (MvPolynomial (Set (LargeFieldVariableIndex c)) k)) (LargeAlgClosedField k c)).injective.comp
      ((IsFractionRing.injective (MvPolynomial (Set (LargeFieldVariableIndex c)) k)
        (FractionRing (MvPolynomial (Set (LargeFieldVariableIndex c)) k))).comp MvPolynomial.X_injective)
  have hT : #(LargeFieldVariableIndex c) = c + ℵ₀ := by
    rw [mk_sum, mk_out, mk_uLift, mk_nat, lift_id, lift_aleph0, lift_aleph0]
  have h1 : max c ℵ₀ ≤ #(LargeFieldVariableIndex c) := by
    rw [hT]; exact max_le (le_self_add) (le_add_self)
  have h2 : max c ℵ₀ < #(Set (LargeFieldVariableIndex c)) := by
    rw [mk_set]; exact h1.trans_lt (cantor _)
  exact h2.trans_le (mk_le_of_injective inj)

theorem existsHahnFieldRealizingValuations : ExistsHahnFieldRealizingValuations.{u} := by
  intro k _ c
  let _ := algebraLargeAlgClosedField k c
  have h := max_alephZero_lt_mk_largeAlgClosedField k c
  have hκ : ℵ₀ < #(LargeAlgClosedField k c) := (le_max_right _ _).trans_lt h
  refine ⟨LargeAlgClosedField k c, inferInstance, algebraLargeAlgClosedField k c, inferInstance, hκ, (le_max_left _ _).trans_lt h, ?_⟩
  intro K _ _ hK v hv
  exact Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension.exists_algHom_nnnorm_eq_valuation hκ K hK v hv

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
