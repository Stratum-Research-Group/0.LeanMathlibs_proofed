import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootConstruction
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootFromShape
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

theorem hasShape_of_isRoot (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hv : rootValue p w C) (hr : rootRingElement p w C) (hq : primitiveElement p w C) : HasSemistableShapeAfterRootExtraction p w C := by
  intro hp hS r s x W θ hsh N x' θ' F1 hT hF1 n hn0 hn T hTs
  have : IsAlgClosed Ω := hS.2.1
  choose x'' hx'' using fun i => IsAlgClosed.exists_pow_nat_eq (x' i) hn0
  have hsh2 : IsSemistableShape w C x'' W θ' :=
    root_hasShape p w C hv hr hp hS hT.2.2.2.1 hn0 hn x'' hx''
  let F2 : IntermediateField C Ω := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.henselizationField w (grothendieckGroup C x'' W θ')
  have hF2 : (F2 : Set Ω) = henselization w (grothendieckGroup C x'' W θ') := rfl
  have hK : grothendieckGroup C x' W θ' ≤ F2 := by
    refine adjoin_le_iff.2 ?_
    rintro a ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ha)
    · rw [← hx'' i]
      exact pow_mem (mem_of_mem_baseField w _ F2 hF2 (variable_mem_baseField C x'' W θ' i)) _
    · exact mem_of_mem_baseField w _ F2 hF2 (generator_mem_baseField C x'' W θ' j)
    · rw [Set.mem_singleton_iff] at ha
      subst ha
      exact mem_of_mem_baseField w _ F2 hF2 (root_mem_baseField C x'' W a)
  have h12 : F1 ≤ F2 := fun a ha => by
    have haH : a ∈ henselization w (grothendieckGroup C x' W θ') := by rw [← hF1]; exact ha
    have hsub : (grothendieckGroup C x' W θ' : Set Ω) ⊆ henselization w (grothendieckGroup C x'' W θ') := by
      rw [← hF2]; exact fun b hb => hK hb
    have := henselization_subset (grothendieckGroup C x'' W θ') (grothendieckGroup C x' W θ') hsub haH
    rw [← hF2] at this
    exact this
  obtain ⟨θ'', hsh3, h0, happ⟩ := hq hp hS r s x'' W θ' hsh2 F2 hF2 T (fun t ht => by
    obtain ⟨G, hGm, hGc, hGt, hGd⟩ := hTs t ht
    exact ⟨G, hGm, fun i => ⟨h12 (hGc i).1, (hGc i).2⟩, hGt, hGd⟩)
  exact ⟨x'', θ'', hx'', hsh3, h0, happ⟩

theorem exists_root_of_isOpen (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hv : rootValue p w C) (hr : rootRingElement p w C) (hq : primitiveElement p w C) : ResidueFieldCompatible p w C :=
  exists_root_of_shape p w C (hasShape_of_isRoot p w C hv hr hq)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
