import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.SimpleRoot
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.ShapeOfRoot
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootPow
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationExtensions.HenselizationExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

theorem isPrimitive_of_lift (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hl : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement.liftToHenselization p w C) (hU : UnramifiedLift p w C) : primitiveElement p w C := by
  intro hp hS r s x'' W θ0 hsh F2 hF2 T hT
  obtain ⟨θ'', P, hcl3, hres, hF2res, happ, h0, hTa⟩ := hl hp hS r s x'' W θ0 hsh F2 hF2 T hT
  have hθ : thetaElement w C W θ'' :=
    ⟨hcl3.1, P, hcl3.2.1, hcl3.2.2.1, hcl3.2.2.2.1, hcl3.2.2.2.2⟩
  refine ⟨θ'', ⟨hsh.1, hsh.2.1, hθ, valuation_lt_of_isRoot p w C hU hp hS hsh hθ, ?_⟩, h0, hTa⟩
  intro u hu hu1
  let H : IntermediateField C Ω := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.henselizationField w (localizedAlgebra C x'' W)
  have hH : (H : Set Ω) = henselization w (localizedAlgebra C x'' W) := rfl
  have hLH : ∀ {a}, a ∈ localizedAlgebra C x'' W → a ∈ H := fun ha => mem_of_mem_baseField w _ H hH ha
  have hWH : ∀ j, W j ∈ H := fun j =>
    hLH (subset_adjoin C _ (Set.mem_union_right _ ⟨j, rfl⟩))
  have hxH : ∀ i, x'' i ∈ H := fun i =>
    hLH (subset_adjoin C _ (Set.mem_union_left _ ⟨i, rfl⟩))
  obtain ⟨G, hGm, hGc, hGt, hGd⟩ := isSimpleRoot_of_closure (norm_generator hsh) hθ H hWH
  obtain ⟨-, -, -, -, hres5⟩ := hU hp hS H G θ'' (isRoot_map_algEquiv p w C hp hS _ H hH) hGc hθ.1 hGt hGd
  have hK : grothendieckGroup C x'' W θ'' ≤ (adjoin H ({θ''} : Set Ω)).restrictScalars C := by
    refine adjoin_le_iff.2 ?_
    rintro a ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ha)
    · exact (mem_restrictScalars C).2 ((adjoin H ({θ''} : Set Ω)).algebraMap_mem ⟨_, hxH i⟩)
    · exact (mem_restrictScalars C).2 ((adjoin H ({θ''} : Set Ω)).algebraMap_mem ⟨_, hWH j⟩)
    · rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact (mem_restrictScalars C).2 (mem_adjoin_simple_self H θ'')
  have h5 := hres5 u ((mem_restrictScalars C).1 (hK hu)) hu1.le
  have hHF2 : ∀ a ∈ H, a ∈ F2 := by
    intro a ha
    have hsub : (localizedAlgebra C x'' W : Set Ω) ⊆ henselization w (grothendieckGroup C x'' W θ0) := fun b hb =>
      mem_henselization_of_mem w _ (adjoin_le_baseField C x'' W θ0 hb)
    have := henselization_subset (grothendieckGroup C x'' W θ0) (localizedAlgebra C x'' W) hsub ha
    rw [← hF2] at this
    exact this
  have hkS : ∀ y ∈ ResidueReduction.specialFiberResidueField (w := w) H.toSubfield, y ∈ Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement.henselizationBaseExtension w C W θ0 T := by
    rintro _ ⟨c, hc, hc1, rfl⟩
    exact hF2res c (hHF2 c hc) hc1
  let Eb' : IntermediateField (ResidueReduction.specialFiberResidueField (w := w) H.toSubfield) (ResidueReduction.residueField w) :=
    (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement.henselizationBaseExtension w C W θ0 T).toIntermediateField (fun y => hkS _ y.2)
  have hle : adjoin (ResidueReduction.specialFiberResidueField (w := w) H.toSubfield) ({ResidueReduction.residueMap w θ''} : Set (ResidueReduction.residueField w)) ≤ Eb' :=
    adjoin_le_iff.2 (Set.singleton_subset_iff.2 (show ResidueReduction.residueMap w θ'' ∈ Eb' from hres))
  exact happ u hu1.le (hle h5)

theorem exists_root (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hl : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement.liftToHenselization p w C) (hU : UnramifiedLift p w C) : ResidueFieldCompatible p w C :=
  exists_root_of_isOpen p w C (valuation_root_of_isRoot p w C (isRoot_pow C)) (isRoot_residue_of_isRoot p w C (isRoot_pow C))
    (isPrimitive_of_lift p w C hl hU)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
