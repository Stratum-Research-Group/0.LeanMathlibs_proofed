import Desingularization.SemistableReduction.StableCharts.KaehlerCoordinateExpansion
import Desingularization.HenselianFunctions.DeterminantNearOne
import Desingularization.SemistableReduction.StableCharts.LogNormalizer
import Desingularization.SemistableReduction.StableCharts.JacobianBound
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.Charts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def chartNu {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K) (i : C.CoordinateIndex) : K := ⟨C.logNormalizer i, C.mem_field_of_mem_localRing (MonomialElements.logNormalizer_mem_localRing C i)⟩

noncomputable def derivDivNu (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (l : C.CoordinateIndex) (f : K) : K :=
  ⟨d l f, ((hD K C).2 d hd).2.2.1 l f⟩ / chartNu C l

theorem coe_derivDivNu (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K)
    {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (l : C.CoordinateIndex) (f : K) :
    ((derivDivNu hD C hd l f : K) : Ω) = d l f / C.logNormalizer l := rfl

theorem derivationMatrix_eq_mul (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K E : IntermediateField k Ω} (C₁ C'' : MonomialChart (normValuation Ω) K)
    {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivationBasis d) (P : K →ₐ[k] Ω) (hPE : ∀ f, P f ∈ E)
    (Dr : C₁.CoordinateIndex → Derivation k E Ω) :
    (of fun i j => Dr i ⟨P (coordInField C₁ j), hPE _⟩ / P (chartNu C₁ j)) =
      (of fun i i' => Dr i ⟨P (coordInField C'' (indexEquiv C₁ C'' i')), hPE _⟩ / P (chartNu C'' (indexEquiv C₁ C'' i'))) *
      (of fun i' j => P (derivDivNu hD C'' hd (indexEquiv C₁ C'' i') (coordInField C₁ j) / chartNu C₁ j * chartNu C'' (indexEquiv C₁ C'' i'))) := by
  ext i j
  simp only [of_apply, mul_apply]
  rw [derivation_map_eq_sum_coordInField hD C'' hd (derivDivNu hD C'' hd) (fun l f => coe_derivDivNu hD C'' hd l f) P hPE (Dr i) (coordInField C₁ j),
    Finset.sum_div]
  refine (Fintype.sum_equiv (indexEquiv C₁ C'') _ _ fun i' => ?_).symm
  have hn : P (chartNu C'' (indexEquiv C₁ C'' i')) ≠ 0 := by
    intro h
    have h' : chartNu C'' (indexEquiv C₁ C'' i') = 0 := (map_eq_zero_iff P P.toRingHom.injective).1 h
    exact logNormalizer_ne_zero C'' _ (congrArg Subtype.val h')
  simp only [Matrix.of_apply]
  rw [map_mul, map_div₀]
  field_simp

end Desingularization.SemistableReduction.FormalFlows.DerivationExtensionClosure
