import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.TranscendenceDegrees
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldSteps
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep (L L' : Type u) [Field L] [Field L'] : Prop :=
  ∃ _ : Algebra L L', Algebra.IsAlgebraic L L'

variable {L L' : Type u} [Field L] [Field L']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.toAlgebra_algebraMap_eq (inst : Algebra L L') : (algebraMap L L').toAlgebra = inst :=
  Algebra.algebra_ext _ _ (fun _ => rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep.trdeg_int_eq (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep L L') : Algebra.trdeg ℤ L = Algebra.trdeg ℤ L' := by
  obtain ⟨inst, hf⟩ := h
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_eq_of_isAlgebraic (algebraMap L L') ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.toAlgebra_algebraMap_eq inst).symm ▸ hf)
  rwa [Cardinal.lift_id, Cardinal.lift_id] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep.trdeg_zmod_eq (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L] [Algebra (ZMod p) L'] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep L L') :
    Algebra.trdeg (ZMod p) L = Algebra.trdeg (ZMod p) L' := by
  obtain ⟨inst, hf⟩ := h
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_zmod_eq_of_isAlgebraic p (algebraMap L L') ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.toAlgebra_algebraMap_eq inst).symm ▸ hf)
  rwa [Cardinal.lift_id, Cardinal.lift_id] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep.natCast_eq_zero_iff (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep L L') (n : ℕ) : (n : L) = 0 ↔ (n : L') = 0 := by
  obtain ⟨inst, -⟩ := h
  rw [← map_natCast (algebraMap L L'), map_eq_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep.of_surjective (f : L →+* L') (hf : Function.Surjective f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep L L' := by
  let := f.toAlgebra
  refine ⟨f.toAlgebra, ⟨fun y => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hf y
  exact isAlgebraic_algebraMap (R := L) (A := L') x

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraicFieldStep_of_isIso_residueFieldMap [IsIso (f.residueFieldMap x)] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep (Y.residueField (f x)) (X.residueField x) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep.of_surjective (f.residueFieldMap x).hom (ConcreteCategory.bijective_of_isIso _).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraicFieldStep_of_stalkMap_surjective (hs : Function.Surjective (f.stalkMap x)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep (Y.residueField (f x)) (X.residueField x) := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep.of_surjective (f.residueFieldMap x).hom ?_
  intro y
  obtain ⟨s, rfl⟩ := X.residue_surjective x y
  obtain ⟨t, rfl⟩ := hs s
  refine ⟨Y.residue (f x) t, ?_⟩
  rw [← CommRingCat.comp_apply, Scheme.residue_residueFieldMap, CommRingCat.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.algebraicFieldStep_of_etale [Etale f] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldStep (Y.residueField (f x)) (X.residueField x) := by
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Algebra.EssFiniteType (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap f x
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    FormallyUnramified.stalkMap f x
  have : Module.Finite (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) := inferInstance
  exact ⟨_, Algebra.IsAlgebraic.of_finite (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
    (IsLocalRing.ResidueField (X.presheaf.stalk x))⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.exists_minimal_generization {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X] (z : X) :
    ∃ ζ : X, ζ ⤳ z ∧ ∀ y, y ⤳ ζ → y = ζ := by
  have hC : IsIrreducible (irreducibleComponent z) := isIrreducible_irreducibleComponent
  have hCc : IsClosed (irreducibleComponent z) := isClosed_irreducibleComponent
  have hg : IsGenericPoint hC.genericPoint (irreducibleComponent z) := by
    have := hC.isGenericPoint_genericPoint_closure
    rwa [hCc.closure_eq] at this
  refine ⟨hC.genericPoint, hg.specializes mem_irreducibleComponent, fun y hy => ?_⟩
  have h1 : irreducibleComponent z ⊆ closure {y} := by
    rw [← hg.def]; exact specializes_iff_closure_subset.mp hy
  have h2 : closure {y} = irreducibleComponent z :=
    ((irreducibleComponent_mem_irreducibleComponents z).eq_of_le isIrreducible_singleton.closure h1).symm
  exact (isGenericPoint_def.mpr h2).eq hg

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.AlgebraicFieldSteps
