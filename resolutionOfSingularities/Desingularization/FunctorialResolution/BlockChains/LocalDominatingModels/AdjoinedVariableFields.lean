import Desingularization.SemistableReduction.LocalDominatingModels.AdjoinedVariableFields
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PointwiseOrderReduction
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
namespace CubeSystemExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable)
universe u
variable {k : Type u} [Field k]

noncomputable section

abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : Type u := FractionRing (MvPolynomial Desingularization.Patching.Variable A.K)

abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientVar (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (v : Desingularization.Patching.Variable) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A := algebraMap (MvPolynomial Desingularization.Patching.Variable A.K) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A) (MvPolynomial.X v)

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) : IntermediateField k (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A) :=
  IntermediateField.adjoin k (Set.range (algebraMap A.K (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A)) ∪ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientVar A '' (S : Set Desingularization.Patching.Variable))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField_mono (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S ≤ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A T :=
  IntermediateField.adjoin.mono _ _ _
    (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.algebraMap_mem_adjoinVarsField (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) (x : A.K) : algebraMap A.K (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A) x ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientVar_mem_adjoinVarsField (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) (a : ↥S) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientVar A a.1 ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨a.1, a.2, rfl⟩)

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) : A.K →ₐ[k] _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S :=
  (IsScalarTower.toAlgHom k A.K (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A)).codRestrict (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S).toSubalgebra (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.algebraMap_mem_adjoinVarsField A S)

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) (a : ↥S) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S := ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientVar A a.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientVar_mem_adjoinVarsField A S a⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoin_baseInclusion_adjoinVar_eq_top (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) :
    IntermediateField.adjoin k (Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S) ∪ Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S)) = ⊤ := by
  have hm := IntermediateField.adjoin_map (F := k) (S := Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S) ∪ Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S)) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S).val
  have hs : ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S).val : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A) '' (Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S) ∪ Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S)) =
      Set.range (algebraMap A.K (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A)) ∪ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientVar A '' (S : Set Desingularization.Patching.Variable) := by
    ext y; constructor
    · rintro ⟨z, (⟨x, rfl⟩ | ⟨a, rfl⟩), rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨a.1, a.2, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S x, Or.inl ⟨x, rfl⟩, rfl⟩
      · exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S ⟨a, ha⟩, Or.inr ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  rw [hs] at hm
  rw [eq_top_iff]
  intro y _
  have hy : (y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A) ∈ (IntermediateField.adjoin k (Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S) ∪ Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S))).map (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S).val := by
    rw [hm]; exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  have : z = y := Subtype.ext hzy
  rw [← this]; exact hz

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.algebraicIndependent_adjoinVar (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) : AlgebraicIndependent (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S).fieldRange (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S) := by
  have H0 := (MvPolynomial.algebraicIndependent_X Desingularization.Patching.Variable A.K).map'
    (f := IsScalarTower.toAlgHom A.K (MvPolynomial Desingularization.Patching.Variable A.K) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A))
    (IsFractionRing.injective (MvPolynomial Desingularization.Patching.Variable A.K) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A))
  have H : AlgebraicIndependent A.K (fun a : ↥S => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientVar A a.1) := H0.comp _ Subtype.val_injective
  let φ : A.K →+* (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S).fieldRange :=
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S).toRingHom.codRestrict (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S).fieldRange (fun x => ⟨x, rfl⟩)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y hxy => (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S).toRingHom.injective (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  let ψ := RingEquiv.ofBijective φ hφ
  refine H.of_ringHom_of_comp_eq (g := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S).val.toRingHom) ψ.symm ψ.symm.injective ?_
  ext y
  obtain ⟨x, rfl⟩ := ψ.surjective y
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
  rfl

end
end CubeSystemExtension
end Desingularization.SemistableReduction.Cubes
