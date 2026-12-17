import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DerivationCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DeterminantNearOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianBound
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def logScaleInField {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : K := ⟨C.logScale i, C.mem_field_of_mem_ring (MonomialElements.logScale_mem_ring C i)⟩

noncomputable def normalizedDerivative (hD : DualDerivationsExist k Ω (normValuation Ω)) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (l : C.CoordinateIndex) (f : K) : K :=
  ⟨d l f, ((hD K C).2 d hd).2.2.1 l f⟩ / logScaleInField C l

theorem coe_normalizedDerivative (hD : DualDerivationsExist k Ω (normValuation Ω)) {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (l : C.CoordinateIndex) (f : K) :
    ((normalizedDerivative hD C hd l f : K) : Ω) = d l f / C.logScale l := rfl

theorem derivationMatrix_eq_mul_normalizedDerivative (hD : DualDerivationsExist k Ω (normValuation Ω)) {K E : IntermediateField k Ω} (C₁ C'' : ValuationChart (normValuation Ω) K)
    {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivationBasis d) (P : K →ₐ[k] Ω) (hPE : ∀ f, P f ∈ E)
    (Dr : C₁.CoordinateIndex → Derivation k E Ω) :
    (of fun i j => Dr i ⟨P (coordInField C₁ j), hPE _⟩ / P (logScaleInField C₁ j)) =
      (of fun i i' => Dr i ⟨P (coordInField C'' (indexEquiv C₁ C'' i')), hPE _⟩ / P (logScaleInField C'' (indexEquiv C₁ C'' i'))) *
      (of fun i' j => P (normalizedDerivative hD C'' hd (indexEquiv C₁ C'' i') (coordInField C₁ j) / logScaleInField C₁ j * logScaleInField C'' (indexEquiv C₁ C'' i'))) := by
  ext i j
  simp only [of_apply, Matrix.mul_apply]
  rw [derivation_comp_eq_sum_mul_coordInField hD C'' hd (normalizedDerivative hD C'' hd) (fun l f => coe_normalizedDerivative hD C'' hd l f) P hPE (Dr i) (coordInField C₁ j),
    Finset.sum_div]
  refine (Fintype.sum_equiv (indexEquiv C₁ C'') _ _ fun i' => ?_).symm
  have hn : P (logScaleInField C'' (indexEquiv C₁ C'' i')) ≠ 0 := by
    intro h
    have h' : logScaleInField C'' (indexEquiv C₁ C'' i') = 0 := (map_eq_zero_iff P P.toRingHom.injective).1 h
    exact logScale_ne_zero C'' _ (congrArg Subtype.val h')
  rw [map_mul, map_div₀]
  field_simp

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
