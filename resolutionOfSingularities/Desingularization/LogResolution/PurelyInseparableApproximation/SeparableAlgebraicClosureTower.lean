import Desingularization.LogResolution.PurelyInseparableApproximation.LinearDisjointSeparableAdjoin
open scoped TensorProduct IntermediateField
open Polynomial

namespace Desingularization.LogResolution.DeckTransformations.LinearDisjointness

section
variable {Ω : Type*} [Field Ω]

def subfieldInclusionHom {k₁ k₂ : Type*} [Field k₁] [Field k₂] [Algebra k₁ Ω] [Algebra k₂ Ω]
    (K₁ : IntermediateField k₁ Ω) (K₂ : IntermediateField k₂ Ω) (h : (K₁ : Set Ω) ⊆ K₂) :
    K₁ →+* K₂ where
  toFun c := ⟨c, h c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {k₁ k₂ : Type*} [Field k₁] [Field k₂] [Algebra k₁ Ω] [Algebra k₂ Ω]
  (K₁ : IntermediateField k₁ Ω) (K₂ : IntermediateField k₂ Ω) (h : (K₁ : Set Ω) ⊆ K₂)
include h

theorem algebraMap_comp_subfieldInclusionHom : (algebraMap K₂ Ω).comp (subfieldInclusionHom K₁ K₂ h) = algebraMap K₁ Ω := rfl

theorem subfieldInclusionHom_injective : Function.Injective (subfieldInclusionHom K₁ K₂ h) := fun _ _ hab =>
  Subtype.ext (congrArg Subtype.val hab :)

theorem isAlgebraic_mono {x : Ω} (hx : IsAlgebraic K₁ x) : IsAlgebraic K₂ x := by
  obtain ⟨q, hq0, hq⟩ := hx
  refine ⟨q.map (subfieldInclusionHom K₁ K₂ h), (Polynomial.map_ne_zero_iff (subfieldInclusionHom_injective K₁ K₂ h)).mpr hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, algebraMap_comp_subfieldInclusionHom]
  exact hq

theorem isSeparable_mono {x : Ω} (hx : IsSeparable K₁ x) : IsSeparable K₂ x := by
  have hd : minpoly K₂ x ∣ (minpoly K₁ x).map (subfieldInclusionHom K₁ K₂ h) := by
    apply minpoly.dvd
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, algebraMap_comp_subfieldInclusionHom]
    exact minpoly.aeval K₁ x
  exact Polynomial.Separable.of_dvd ((show (minpoly K₁ x).Separable from hx).map) hd

theorem algebraicIndependent_mono {ι : Type*} {y : ι → Ω} (hy : AlgebraicIndependent K₂ y) :
    AlgebraicIndependent K₁ y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro q hq
  have e : MvPolynomial.aeval y (MvPolynomial.map (subfieldInclusionHom K₁ K₂ h) q) =
      MvPolynomial.aeval y q := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, algebraMap_comp_subfieldInclusionHom]
  have := hy _ (e.trans hq)
  exact MvPolynomial.map_injective _ (subfieldInclusionHom_injective K₁ K₂ h) (this.trans (map_zero _).symm)

end

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_isSeparable_pow_expChar (p : ℕ) [ExpChar k p] {x : Ω} (hx : x ∈ algebraicClosure k Ω) :
    ∃ n : ℕ, IsSeparable k (x ^ p ^ n) := by
  let E := algebraicClosure k Ω
  have : ExpChar (separableClosure k E) p :=
    expChar_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (separableClosure k E) p (⟨x, hx⟩ : E)
  refine ⟨n, ?_⟩
  have h1 : IsSeparable k (z : E) := z.2
  have h2 : E.val (z : E) = x ^ p ^ n := by
    have := congrArg E.val hz
    simpa using this
  rw [← h2]
  unfold IsSeparable
  rw [minpoly.algHom_eq E.val E.val.injective]
  exact h1

theorem separableClosure_le_algebraicClosure : separableClosure k Ω ≤ algebraicClosure k Ω := fun _ hx =>
  (mem_algebraicClosure_iff'.mpr (IsSeparable.isIntegral hx))

theorem linearDisjoint_adjoin_separableClosure_algebraicClosure (p : ℕ) [ExpChar k p] (sepField : IntermediateField k Ω) {ι : Type*} (y : ι → Ω)
    (hy : AlgebraicIndependent k y)
    (hsepY : ∀ a ∈ sepField, IsSeparable (IntermediateField.adjoin k (Set.range y)) a) :
    (IntermediateField.adjoin (separableClosure k Ω) (sepField : Set Ω)).LinearDisjoint
      (IntermediateField.extendScalars (separableClosure_le_algebraicClosure (k := k) (Ω := Ω))) := by
  set ks := separableClosure k Ω
  set ka' := IntermediateField.extendScalars (separableClosure_le_algebraicClosure (k := k) (Ω := Ω))
  set L : IntermediateField ks Ω := IntermediateField.adjoin ks (Set.range y)
  set M : IntermediateField L Ω := IntermediateField.adjoin L (sepField : Set Ω)
  have hyka : AlgebraicIndependent (algebraicClosure k Ω) y := hy.extendScalars _
  have hyka' : AlgebraicIndependent ka' y :=
    algebraicIndependent_mono ka' (algebraicClosure k Ω) (fun _ h => h) hyka
  have H1 : ka'.LinearDisjoint L := (linearDisjoint_adjoin_field_of_algebraicIndependent ka' y hyka').symm
  have : ExpChar ks p := expChar_of_injective_algebraMap (algebraMap k ks).injective p
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap ks L).injective p
  have hpi : IsPurelyInseparable L (IntermediateField.adjoin L (ka' : Set Ω)) := by
    rw [IntermediateField.isPurelyInseparable_adjoin_iff_pow_mem L Ω p]
    intro x hx
    obtain ⟨n, hn⟩ := exists_isSeparable_pow_expChar p (k := k) (x := x) hx
    refine ⟨n, ⟨⟨x ^ p ^ n, ?_⟩, rfl⟩⟩
    exact L.algebraMap_mem ⟨x ^ p ^ n, hn⟩
  have hyL : Set.range y ⊆ (L.restrictScalars k : Set Ω) := by
    rintro _ ⟨i, rfl⟩
    rw [IntermediateField.coe_restrictScalars]
    exact IntermediateField.subset_adjoin ks (Set.range y) ⟨i, rfl⟩
  have hYL : ((IntermediateField.adjoin k (Set.range y) : IntermediateField k Ω) : Set Ω) ⊆ L := by
    have h := IntermediateField.adjoin_le_iff.mpr hyL
    intro z hz
    have := h hz
    rwa [IntermediateField.mem_restrictScalars] at this
  have hsepM : Algebra.IsSeparable L M :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable L Ω).mpr
      (fun a ha => isSeparable_mono _ L hYL (hsepY a ha))
  have H2 : (IntermediateField.adjoin L (ka' : Set Ω)).LinearDisjoint M :=
    (IntermediateField.linearDisjoint_of_isPurelyInseparable_of_isSeparable
      (E := IntermediateField.adjoin L (ka' : Set Ω)) M).symm
  have T := linearDisjoint_restrictScalars_of_tower ka' L M H1 H2
  refine T.symm.of_le_left ?_
  rw [IntermediateField.adjoin_le_iff, IntermediateField.coe_restrictScalars]
  exact IntermediateField.subset_adjoin L (sepField : Set Ω)

end
end Desingularization.LogResolution.DeckTransformations.LinearDisjointness
