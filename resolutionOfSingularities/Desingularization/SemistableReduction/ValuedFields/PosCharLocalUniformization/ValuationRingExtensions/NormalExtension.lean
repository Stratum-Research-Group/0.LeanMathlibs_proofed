import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.UnramifiedLiftConstruction
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.ValuationCompatible
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction

theorem aeval_generators_mem_baseField {Ω : Type u} [Field Ω] {C : Subfield Ω} {r s : ℕ} {x : Fin r → Ω} {W : Fin s → Ω}
    {θ : Ω} (q : MvPolynomial (Fin s) C) : evalWeight C W q ∈ grothendieckGroup C x W θ := by
  have hAdj : evalWeight C W q ∈ Algebra.adjoin C (Set.range W) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q, rfl⟩
  have hField := algebra_adjoin_le_adjoin C (Set.range W) hAdj
  exact adjoin.mono C (Set.range W) _ (fun a ha => Or.inl (Or.inr ha)) hField

theorem extension_of_normal (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    NormalizationCompatible p w C := by
  intro hp hS r s N x W θ x' θ' F F' hsh hT hF hF' c hc
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := hS.1
  have : IsAlgClosed Ω := hS.2.1
  have : IsAlgClosed C := hS.2.2.2.1
  have : CharP C p := (RingHom.charP_iff_charP C.subtype p).2 inferInstance
  have hw : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.trivialValuation C Ω w := Or.inr hS.2.2.2
  have hI := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselizations_isomorphic (p := p) hw (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselization_isHenselian hw)
  have hFiso : Desingularization.SemistableReduction.RegularModels.LocalUniformization.HasIsomorphicValueGroup w F := hI (grothendieckGroup C x W θ) F hF
  have hmemF : ∀ a ∈ grothendieckGroup C x W θ, a ∈ F := fun a ha => by
    have hmem : a ∈ (F : Set Ω) := by
      rw [hF]
      exact mem_henselization_of_mem w _ ha
    exact hmem
  have hW1 : ∀ l, w (W l) ≤ 1 := fun l => (valuation_eq_one w hsh l).le
  obtain ⟨hθ1, P, hPc, -, hroot, hder⟩ := hT.2.2.2.1.2.2.1
  have hGc : ∀ i, (P.map (evalWeight C W)).coeff i ∈ F ∧ w ((P.map (evalWeight C W)).coeff i) ≤ 1 :=
    fun i => by
      rw [coeff_map]
      exact ⟨hmemF _ (aeval_generators_mem_baseField (x := x) (θ := θ) _), (residue_aeval_generators hW1 (P.coeff i) (hPc i)).1⟩
  exact (exists_unramified_lift p w C hp hS F (P.map (evalWeight C W)) θ' hFiso hGc hθ1 hroot hder).2.2.1 c hc

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
