import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
namespace EmbeddedCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

noncomputable section

abbrev AmbientField (A : LocalizedFrame vk) : Type u := FractionRing (MvPolynomial VariableIndex A.K)

abbrev ambientVar (A : LocalizedFrame vk) (v : VariableIndex) : AmbientField A := algebraMap (MvPolynomial VariableIndex A.K) (AmbientField A) (MvPolynomial.X v)

def adjoinVarsSubfield (A : LocalizedFrame vk) (S : Finset VariableIndex) : IntermediateField k (AmbientField A) :=
  IntermediateField.adjoin k (Set.range (algebraMap A.K (AmbientField A)) ∪ ambientVar A '' (S : Set VariableIndex))

theorem adjoinVarsSubfield_mono (A : LocalizedFrame vk) {S T : Finset VariableIndex} (h : S ⊆ T) : adjoinVarsSubfield A S ≤ adjoinVarsSubfield A T :=
  IntermediateField.adjoin.mono _ _ _
    (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))

theorem algebraMap_mem_adjoinVarsSubfield (A : LocalizedFrame vk) (S : Finset VariableIndex) (x : A.K) : algebraMap A.K (AmbientField A) x ∈ adjoinVarsSubfield A S :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)

theorem ambientVar_mem_adjoinVarsSubfield (A : LocalizedFrame vk) (S : Finset VariableIndex) (a : ↥S) : ambientVar A a.1 ∈ adjoinVarsSubfield A S :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨a.1, a.2, rfl⟩)

def baseToAdjoinVarsSubfield (A : LocalizedFrame vk) (S : Finset VariableIndex) : A.K →ₐ[k] adjoinVarsSubfield A S :=
  (IsScalarTower.toAlgHom k A.K (AmbientField A)).codRestrict (adjoinVarsSubfield A S).toSubalgebra (algebraMap_mem_adjoinVarsSubfield A S)

def adjoinVarsSubfieldVar (A : LocalizedFrame vk) (S : Finset VariableIndex) (a : ↥S) : adjoinVarsSubfield A S := ⟨ambientVar A a.1, ambientVar_mem_adjoinVarsSubfield A S a⟩

theorem coe_baseToAdjoinVarsSubfield_apply (A : LocalizedFrame vk) (S : Finset VariableIndex) (x : A.K) : ((baseToAdjoinVarsSubfield A S x : adjoinVarsSubfield A S) : AmbientField A) = algebraMap A.K (AmbientField A) x := rfl

theorem adjoin_range_union_range_eq_top (A : LocalizedFrame vk) (S : Finset VariableIndex) :
    IntermediateField.adjoin k (Set.range (baseToAdjoinVarsSubfield A S) ∪ Set.range (adjoinVarsSubfieldVar A S)) = ⊤ := by
  have hm := IntermediateField.adjoin_map (F := k) (S := Set.range (baseToAdjoinVarsSubfield A S) ∪ Set.range (adjoinVarsSubfieldVar A S)) (adjoinVarsSubfield A S).val
  have hs : ((adjoinVarsSubfield A S).val : adjoinVarsSubfield A S → AmbientField A) '' (Set.range (baseToAdjoinVarsSubfield A S) ∪ Set.range (adjoinVarsSubfieldVar A S)) =
      Set.range (algebraMap A.K (AmbientField A)) ∪ ambientVar A '' (S : Set VariableIndex) := by
    ext y; constructor
    · rintro ⟨z, (⟨x, rfl⟩ | ⟨a, rfl⟩), rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨a.1, a.2, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨baseToAdjoinVarsSubfield A S x, Or.inl ⟨x, rfl⟩, rfl⟩
      · exact ⟨adjoinVarsSubfieldVar A S ⟨a, ha⟩, Or.inr ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  rw [hs] at hm
  rw [eq_top_iff]
  intro y _
  have hy : (y : AmbientField A) ∈ (IntermediateField.adjoin k (Set.range (baseToAdjoinVarsSubfield A S) ∪ Set.range (adjoinVarsSubfieldVar A S))).map (adjoinVarsSubfield A S).val := by
    rw [hm]; exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  have : z = y := Subtype.ext hzy
  rw [← this]; exact hz

theorem algebraicIndependent_adjoinVarsSubfieldVar (A : LocalizedFrame vk) (S : Finset VariableIndex) : AlgebraicIndependent (baseToAdjoinVarsSubfield A S).fieldRange (adjoinVarsSubfieldVar A S) := by
  have H0 := (MvPolynomial.algebraicIndependent_X VariableIndex A.K).map'
    (f := IsScalarTower.toAlgHom A.K (MvPolynomial VariableIndex A.K) (AmbientField A))
    (IsFractionRing.injective (MvPolynomial VariableIndex A.K) (AmbientField A))
  have H : AlgebraicIndependent A.K (fun a : ↥S => ambientVar A a.1) := H0.comp _ Subtype.val_injective
  let φ : A.K →+* (baseToAdjoinVarsSubfield A S).fieldRange :=
    (baseToAdjoinVarsSubfield A S).toRingHom.codRestrict (baseToAdjoinVarsSubfield A S).fieldRange (fun x => ⟨x, rfl⟩)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y hxy => (baseToAdjoinVarsSubfield A S).toRingHom.injective (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  let ψ := RingEquiv.ofBijective φ hφ
  refine H.of_ringHom_of_comp_eq (g := (adjoinVarsSubfield A S).val.toRingHom) ψ.symm ψ.symm.injective ?_
  ext y
  obtain ⟨x, rfl⟩ := ψ.surjective y
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
  rfl

end
end EmbeddedCubes
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
