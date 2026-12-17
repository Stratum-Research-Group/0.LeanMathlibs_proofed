import Desingularization.SemistableReduction.StableCharts.RadiusWitness
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem FormalFlowExtension.exists_formalFlow_cast_of_eq {L L' : IntermediateField k Ω} (h : L = L') (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L)
    (R : MonomialChart (normValuation Ω) L') (hR : R = ChartCast.castChart h C) :
    ∃ A₁ : FormalFlow L', A₁.Sg = A.Sg ∧ A₁.cap = A.cap ∧
      (∀ (f : L) (f' : L') (e : ℕ), (f : Ω) = f' → A₁.coeff e f' = A.coeff e f) ∧
      (∀ (f : L) (f' : L'), (f : Ω) = f' → A.τ f = PowerSeries.C f → A₁.τ f' = PowerSeries.C f') ∧
      R.R = C.R ∧ (∀ B : Subalgebra k Ω, R.HasMonomialDenominatorsOver B ↔ C.HasMonomialDenominatorsOver B) ∧
      (∀ z, ScaledCoeffsInChart A₁ R z ↔ ScaledCoeffsInChart A C z) ∧ (∀ z, HasUnitScaledCoeff A₁ R z ↔ HasUnitScaledCoeff A C z) := by
  subst hR
  refine ⟨ChartCast.castCoordinate h A, ChartCast.localSubalgebra_castCoordinate h A, ChartCast.radiusBound_castCoordinate h A, ?_, ?_,
    ChartCast.localRing_castChart h C, ChartCast.hasMonomialDenominatorsOver_castChart_iff h C, ChartCast.scaledCoeffsInChart_cast_iff h A C,
    ChartCast.hasUnitScaledCoeff_cast_iff h A C⟩
  · intro f f' e hf
    exact ChartCast.coeff_castCoordinate h A f f' hf e
  · intro f f' hf hA
    exact ChartCast.castCoordinate_toPowerSeries_eq_C h A f f' hf hA

theorem FormalFlowExtension.exists_extendsTo_of_eq {L L₁ L₂ : IntermediateField k Ω} (A₀ : FormalFlow L) (h : L₁ = L₂) (h₁ : L ≤ L₁) (h₂ : L ≤ L₂)
    {Z Z' : Set Ω} (hZ : Z = Z') (Ap : FormalFlow L₁) (hA : A₀.ExtendsTo h₁ Z Ap) :
    ∃ A' : FormalFlow L₂, A₀.ExtendsTo h₂ Z' A' ∧ A'.Sg = Ap.Sg := by
  subst hZ
  exact ⟨ChartCast.castCoordinate h Ap, extendsTo_castCoordinate A₀ h h₁ h₂ _ Ap hA, ChartCast.localSubalgebra_castCoordinate h Ap⟩

theorem FormalFlowExtension.centerSubalgebra_centerSubalgebra_sup_adjoin_eq (S : Set Ω) (u : Ω) (Rb Ru RZ : Set Ω) (h : RZ = Rb ∪ Ru) :
    localizationAtCenterSubalgebra (normValuation Ω) (localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k S ⊔ Algebra.adjoin k (insert u Rb)) ⊔ Algebra.adjoin k Ru) =
      localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k S ⊔ Algebra.adjoin k (insert u RZ)) := by
  rw [localizationAtCenterSubalgebra_sup_left, sup_assoc, ← Algebra.adjoin_union, h, Set.insert_union]

theorem FormalFlowExtension.image_eq_image_inclusion {L L' : IntermediateField k Ω} (h : L ≤ L') (g : L' → Ω) (S : Subalgebra k Ω)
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

end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows
