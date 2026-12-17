import Desingularization.LogResolution.StableChartRefinement.RadiusWitnesses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem FormalFlowExistence.exists_formalFlow_of_eq_castChart {L L' : IntermediateField k Ω} (h : L = L') (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L)
    (R : ValuationChart (normValuation Ω) L') (hR : R = ChartCast.castChart h C) :
    ∃ A₁ : FormalFlow L', A₁.Sg = A.Sg ∧ A₁.cap = A.cap ∧
      (∀ (f : L) (f' : L') (e : ℕ), (f : Ω) = f' → A₁.coeff e f' = A.coeff e f) ∧
      (∀ (f : L) (f' : L'), (f : Ω) = f' → A.τ f = PowerSeries.C f → A₁.τ f' = PowerSeries.C f') ∧
      R.R = C.R ∧ (∀ B : Subalgebra k Ω, R.HasMonomialDenominators B ↔ C.HasMonomialDenominators B) ∧
      (∀ z, ScaledCoeffsIntegral A₁ R z ↔ ScaledCoeffsIntegral A C z) ∧ (∀ z, ExistsScaledCoeffUnit A₁ R z ↔ ExistsScaledCoeffUnit A C z) := by
  subst hR
  refine ⟨ChartCast.castExpansion h A, ChartCast.castFlow_localSubalgebra h A, ChartCast.castFlow_cap h A, ?_, ?_,
    ChartCast.castChart_centerRing h C, ChartCast.castChart_denOver_iff h C, ChartCast.ringAlpha_castFlow_castChart_iff h A C,
    ChartCast.ringBeta_castFlow_castChart_iff h A C⟩
  · intro f f' e hf
    exact ChartCast.castFlow_coeff h A f f' hf e
  · intro f f' hf hA
    exact ChartCast.castFlow_expansion_eq_C h A f f' hf hA

theorem FormalFlowExistence.exists_isExtensionTo_of_eq {L L₁ L₂ : IntermediateField k Ω} (A₀ : FormalFlow L) (h : L₁ = L₂) (h₁ : L ≤ L₁) (h₂ : L ≤ L₂)
    {Z Z' : Set Ω} (hZ : Z = Z') (Ap : FormalFlow L₁) (hA : A₀.IsExtensionTo h₁ Z Ap) :
    ∃ A' : FormalFlow L₂, A₀.IsExtensionTo h₂ Z' A' ∧ A'.Sg = Ap.Sg := by
  subst hZ
  exact ⟨ChartCast.castExpansion h Ap, isExtensionTo_castExpansion A₀ h h₁ h₂ _ Ap hA, ChartCast.castFlow_localSubalgebra h Ap⟩

theorem FormalFlowExistence.centerSubalgebra_sup_adjoin_insert_union (S : Set Ω) (u : Ω) (Rb Ru RZ : Set Ω) (h : RZ = Rb ∪ Ru) :
    centerSubalgebra (normValuation Ω) (centerSubalgebra (normValuation Ω) (Algebra.adjoin k S ⊔ Algebra.adjoin k (insert u Rb)) ⊔ Algebra.adjoin k Ru) =
      centerSubalgebra (normValuation Ω) (Algebra.adjoin k S ⊔ Algebra.adjoin k (insert u RZ)) := by
  rw [centerSubalgebra_sup_centerSubalgebra, sup_assoc, ← Algebra.adjoin_union, h, Set.insert_union]

theorem FormalFlowExistence.image_eq_image_inclusion {L L' : IntermediateField k Ω} (h : L ≤ L') (g : L' → Ω) (S : Subalgebra k Ω)
    (hS : ∀ x ∈ (S : Set Ω), x ∈ L) :
    (fun f : L' => g f) '' {f | (f : Ω) ∈ S} = (fun f : L => g (inclusion h f)) '' {f | (f : Ω) ∈ S} := by
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨⟨f, hS _ hf⟩, hf, congrArg g (Subtype.ext ?_)⟩
    rw [IntermediateField.coe_inclusion]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨inclusion h f, ?_, rfl⟩
    show ((inclusion h f : L') : Ω) ∈ S
    rw [IntermediateField.coe_inclusion]
    exact hf

end PushedRefinement
end Desingularization.LogResolution.PushedBall
