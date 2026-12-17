import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
namespace EmbeddedCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
universe u
variable {k : Type u} [Field k]

noncomputable section

abbrev ambientField (A : LocalizedFrame k) : Type u := FractionRing (MvPolynomial Variable A.K)

abbrev ambientVar (A : LocalizedFrame k) (v : Variable) : ambientField A := algebraMap (MvPolynomial Variable A.K) (ambientField A) (MvPolynomial.X v)

def adjoinVarsField (A : LocalizedFrame k) (S : Finset Variable) : IntermediateField k (ambientField A) :=
  IntermediateField.adjoin k (Set.range (algebraMap A.K (ambientField A)) ∪ ambientVar A '' (S : Set Variable))

theorem adjoinVarsField_mono (A : LocalizedFrame k) {S T : Finset Variable} (h : S ⊆ T) : adjoinVarsField A S ≤ adjoinVarsField A T :=
  IntermediateField.adjoin.mono _ _ _
    (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))

theorem algebraMap_mem_adjoinVarsField (A : LocalizedFrame k) (S : Finset Variable) (x : A.K) : algebraMap A.K (ambientField A) x ∈ adjoinVarsField A S :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)

theorem ambientVar_mem_adjoinVarsField (A : LocalizedFrame k) (S : Finset Variable) (a : ↥S) : ambientVar A a.1 ∈ adjoinVarsField A S :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨a.1, a.2, rfl⟩)

def toAdjoinVarsField (A : LocalizedFrame k) (S : Finset Variable) : A.K →ₐ[k] adjoinVarsField A S :=
  (IsScalarTower.toAlgHom k A.K (ambientField A)).codRestrict (adjoinVarsField A S).toSubalgebra (algebraMap_mem_adjoinVarsField A S)

def adjoinVar (A : LocalizedFrame k) (S : Finset Variable) (a : ↥S) : adjoinVarsField A S := ⟨ambientVar A a.1, ambientVar_mem_adjoinVarsField A S a⟩

theorem coe_toAdjoinVarsField (A : LocalizedFrame k) (S : Finset Variable) (x : A.K) : ((toAdjoinVarsField A S x : adjoinVarsField A S) : ambientField A) = algebraMap A.K (ambientField A) x := rfl

theorem adjoin_range_union_eq_top (A : LocalizedFrame k) (S : Finset Variable) :
    IntermediateField.adjoin k (Set.range (toAdjoinVarsField A S) ∪ Set.range (adjoinVar A S)) = ⊤ := by
  have hm := IntermediateField.adjoin_map (F := k) (S := Set.range (toAdjoinVarsField A S) ∪ Set.range (adjoinVar A S)) (adjoinVarsField A S).val
  have hs : ((adjoinVarsField A S).val : adjoinVarsField A S → ambientField A) '' (Set.range (toAdjoinVarsField A S) ∪ Set.range (adjoinVar A S)) =
      Set.range (algebraMap A.K (ambientField A)) ∪ ambientVar A '' (S : Set Variable) := by
    ext y; constructor
    · rintro ⟨z, (⟨x, rfl⟩ | ⟨a, rfl⟩), rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨a.1, a.2, rfl⟩
    · rintro (⟨x, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨toAdjoinVarsField A S x, Or.inl ⟨x, rfl⟩, rfl⟩
      · exact ⟨adjoinVar A S ⟨a, ha⟩, Or.inr ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  rw [hs] at hm
  rw [eq_top_iff]
  intro y _
  have hy : (y : ambientField A) ∈ (IntermediateField.adjoin k (Set.range (toAdjoinVarsField A S) ∪ Set.range (adjoinVar A S))).map (adjoinVarsField A S).val := by
    rw [hm]; exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  have : z = y := Subtype.ext hzy
  rw [← this]; exact hz

theorem algebraicIndependent_adjoinVar (A : LocalizedFrame k) (S : Finset Variable) : AlgebraicIndependent (toAdjoinVarsField A S).fieldRange (adjoinVar A S) := by
  have H0 := (MvPolynomial.algebraicIndependent_X Variable A.K).map'
    (f := IsScalarTower.toAlgHom A.K (MvPolynomial Variable A.K) (ambientField A))
    (IsFractionRing.injective (MvPolynomial Variable A.K) (ambientField A))
  have H : AlgebraicIndependent A.K (fun a : ↥S => ambientVar A a.1) := H0.comp _ Subtype.val_injective
  let φ : A.K →+* (toAdjoinVarsField A S).fieldRange :=
    (toAdjoinVarsField A S).toRingHom.codRestrict (toAdjoinVarsField A S).fieldRange (fun x => ⟨x, rfl⟩)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y hxy => (toAdjoinVarsField A S).toRingHom.injective (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  let ψ := RingEquiv.ofBijective φ hφ
  refine H.of_ringHom_of_comp_eq (g := (adjoinVarsField A S).val.toRingHom) ψ.symm ψ.symm.injective ?_
  ext y
  obtain ⟨x, rfl⟩ := ψ.surjective y
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
  rfl

end
end EmbeddedCubes
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
