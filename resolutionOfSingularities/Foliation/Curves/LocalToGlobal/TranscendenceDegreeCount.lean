import Foliation.Curves.LocalToGlobal.ChartRingIndEtale
import Foliation.Compat.Algebra.DimensionFormula
import Foliation.Compat.Algebra.KrullDimAndTrdeg

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Cardinal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

noncomputable def residueCoords (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) : S.CoordIndex → S.residueField :=
  fun p => ⟨S.residueCoord p, Foliation.Curves.LocalToGlobal.residueCoord_mem_residueField hS h1 p⟩

theorem map_adjoin_residueCoords (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) :
    (Algebra.adjoin k (Set.range (residueCoords hS h1))).map (S.residueField.val) =
      Algebra.adjoin k (Set.range S.residueCoord) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem trdeg_residueField_le_card (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) :
    Algebra.trdeg k S.residueField ≤ (Fintype.card S.CoordIndex : Cardinal) := by
  have hmap := map_adjoin_residueCoords hS h1
  let f : Algebra.adjoin k (Set.range (residueCoords hS h1)) →+* Algebra.adjoin k (Set.range S.residueCoord) :=
    { toFun := fun r => ⟨((r : S.residueField) : Ω), by rw [← hmap]; exact ⟨r, r.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro s
    have hs : (s : Ω) ∈ (Algebra.adjoin k (Set.range (residueCoords hS h1))).map S.residueField.val := by rw [hmap]; exact s.2
    obtain ⟨r, hr, hre⟩ := hs
    exact ⟨⟨r, hr⟩, Subtype.ext hre⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (residueCoords hS h1))) S.residueField := by
    refine ⟨fun z => ?_⟩
    have hz : (z : Ω) ∈ relAlgClosure (IntermediateField.adjoin k (Set.range S.residueCoord)) :=
      Ka_le_relAlgClosure_residueCoord hS (Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField z.2)
    rw [mem_relAlgClosure_iff] at hz
    have h2 : IsAlgebraic (Algebra.adjoin k (Set.range S.residueCoord)) (z : Ω) :=
      (IntermediateField.isAlgebraic_adjoin_iff (F := k) (s := Set.range S.residueCoord)).1 hz.isAlgebraic
    exact h2.of_ringHom_of_comp_eq f (S.residueField.val : S.residueField →+* Ω) hf (Subtype.val_injective) rfl
  calc Algebra.trdeg k S.residueField ≤ #(Set.range (residueCoords hS h1)) := Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
    _ ≤ Cardinal.lift #S.CoordIndex := by
        have := Cardinal.mk_range_le_lift (f := residueCoords hS h1)
        rwa [Cardinal.lift_id'] at this
    _ = (Fintype.card S.CoordIndex : Cardinal) := by rw [Cardinal.mk_fintype, Cardinal.lift_natCast]

end Foliation.Curves.LocalToGlobal
