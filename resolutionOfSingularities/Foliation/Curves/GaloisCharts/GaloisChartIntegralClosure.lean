import Mathlib
import Foliation.Curves.GaloisCharts.PiecesGaloisChartsResolution
import Foliation.Curves.GlobalStep.IntegralClosureOfChart

namespace Foliation.Curves.GaloisCharts
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

universe u

theorem isChart_of_fg_integrallyClosed {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (hAfg : A.FG)
    (hAfr : HasFractionField k A) (hAic : IsIntegrallyClosed A) : IsAffineChart A := by
  refine ⟨hAfg, hAfr, fun x hx => ?_⟩
  have := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hAfr
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

theorem integralClosureGaloisProperties : IntegralClosureGaloisProperties.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ _ A hAfg hAfr hAic
  have := perfectBaseField_of_charZero' k
  have hA : IsAffineChart A := isChart_of_fg_integrallyClosed A hAfg hAfr hAic
  have hmem : ∀ x, x ∈ integralClosureIn k A L ↔ IsIntegral A x := fun x => Iff.rfl
  let b := Module.finBasis K L
  have htop : IntermediateField.adjoin K (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range b) := b.mem_span x
    have h1 : Submodule.span K (Set.range b) ≤ Subalgebra.toSubmodule (Algebra.adjoin K (Set.range b)) :=
      Algebra.span_le_adjoin K _
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (h1 hx)
  have hA'ch : IsAffineChart (integralClosureIn k A L) :=
    isChart_integralClosure_of_finite A hA (Set.range b) (Set.finite_range b) (fun z _ => Algebra.IsAlgebraic.isAlgebraic z)
      htop (integralClosureIn k A L) (Set.ext hmem)
  obtain ⟨-, -, hA'ic, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isNoetherian_isNormal_finiteType_of_isChart hA'ch
  refine ⟨hA'ch.1, hA'ch.2.1, hA'ic, fun σ => ?_, ?_⟩
  · have key : ∀ τ : L ≃ₐ[K] L, ∀ x, IsIntegral A x → IsIntegral A (τ x) := fun τ x hx =>
      hx.map (τ.toAlgHom.restrictScalars A)
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hmem _).2 (key σ x ((hmem x).1 hx))
    · intro x hx
      refine ⟨σ.symm x, (hmem _).2 (key σ.symm x ((hmem x).1 hx)), ?_⟩
      show σ (σ.symm x) = x
      exact σ.apply_symm_apply x
  · ext x
    show IsIntegral A (algebraMap K L x) ↔ x ∈ A
    rw [show algebraMap K L x = IsScalarTower.toAlgHom A K L x from rfl,
      isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective]
    constructor
    · exact hA.2.2 x
    · intro hx
      exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

end Foliation.Curves.GaloisCharts
