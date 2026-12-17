import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValueIndependence
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.Henselization
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselLemma
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationUniqueness
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

variable (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)

lemma valuation_isTrivial_of (hS : LocalUniformizationSetting p w C) : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.trivialValuation C Ω w := Or.inr hS.2.2.2

lemma isHenselian_of_exists_root_lift (hS : LocalUniformizationSetting p w C) : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationUniversalProperty C Ω w := by
  haveI : IsAlgClosed C := hS.2.2.2.1
  haveI : IsAlgClosed Ω := hS.2.1
  exact Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselization_isHenselian (valuation_isTrivial_of p w C hS)

lemma exists_root_of_simple_root_residue (hp : p.Prime) (hS : LocalUniformizationSetting p w C) : Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselLemma C Ω w := by
  haveI : IsAlgClosed C := hS.2.2.2.1
  haveI : IsAlgClosed Ω := hS.2.1
  have : Fact p.Prime := ⟨hp⟩
  haveI : CharP Ω p := hS.1
  haveI : CharP C p := (algebraMap C Ω).charP (algebraMap C Ω).injective p
  have hw := valuation_isTrivial_of p w C hS
  have hB := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselization_isHenselian hw
  exact Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.hensel_lemma hw hB (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.newtonPolygon_slopes_eq_valuation_roots hw) (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.henselizations_isomorphic (p := p) hw hB)

theorem valuationRing_isHenselian : HenselianField p w C := fun _ hS K =>
  let ⟨E, hE⟩ := ((isHenselian_of_exists_root_lift p w C hS) K).1; ⟨E, hE⟩

theorem isHenselian_trans : HenselianTransfer p w C := fun _ hS K L h =>
  ((isHenselian_of_exists_root_lift p w C hS) L).2.2.1 K h

theorem exists_unique_root_lift : henselRoot p w C := by
  intro hp hS s W θ0 P L hW hθ0 hW1 hθ1 hP h0 h1
  have hB := isHenselian_of_exists_root_lift p w C hS L
  have hsub : ∀ a ∈ L, a ∈ henselization w L := fun a ha => hB.2.1 ha
  have hc : ∀ i, (P.map (evalWeight C W)).coeff i ∈ henselization w L ∧ w ((P.map (evalWeight C W)).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    exact ⟨hsub _ (eval_mem_of_isValueIndependent C W L hW _), eval_le w C W _ (hP i) (fun l => (hW1 l).le)⟩
  have hlt : w ((P.map (evalWeight C W)).eval θ0) < w ((derivative (P.map (evalWeight C W))).eval θ0) ^ 2 := by
    rw [h1, one_pow]; exact h0
  obtain ⟨θ, hθ, hz, hd, -⟩ := (exists_root_of_simple_root_residue p w C hp hS).1 L _ θ0 hc (hsub _ hθ0) hθ1 hlt
  exact ⟨θ, hθ, by rw [h1] at hd; exact hd, hz⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
