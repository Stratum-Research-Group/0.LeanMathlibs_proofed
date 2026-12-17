import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValuationBasis
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem isAbhyankar_of_isValueIndependent (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (h1 : torsionPart p w C) (h2 : valuationBasis p w C) (h3 : residualPart p w C) : AbhyankarType p w C := by
  intro hp hS L r s hL hI
  obtain ⟨y, hy⟩ := hI.1.1
  have hyv : (∀ i, ((y i : L) : Ω) ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 →
      ∏ i, w ((y i : L) : Ω) ^ a i = w (γ : Ω) → a = 0 := by
    refine ⟨?_, ?_⟩
    · intro i h
      exact hy.1 i (Subtype.ext h)
    · intro a γ hγ h
      exact hy.2 a γ hγ h
  obtain ⟨D, hD⟩ := h1 hp hS L r s hL hI (fun i => y i) (fun i => (y i).2) hyv
  obtain ⟨x, hxL, hx, hgen⟩ := h2 hp hS L r (fun i => y i) D (fun i => (y i).2) hyv hD
  obtain ⟨W, θ0, P, hWL, hθ0L, hres, hθ0, hPc, hlead, hroot, hder, happ⟩ :=
    h3 hp hS L r s hL hI
  exact ⟨x, W, θ0, P, hxL, hWL, hθ0L, hx, hgen, hres, hθ0, hPc, hlead, hroot, hder, happ⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
