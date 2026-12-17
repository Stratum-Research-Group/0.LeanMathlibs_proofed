import Mathlib
import Foliation.AllRanks.Global.Assembly.GenericPointFieldLemmas

open Foliation.Statement.RationalCharts Foliation.Compat.Torification IsLocalRing

universe u

namespace Foliation.AllRanks.Global.Assembly

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem isRegularLocalRing_emptyBoundary_of_coe_eq_field {O : Subalgebra k E} (hO : (O : Set E) = (K : Set E)) :
    ∃ _ : IsRegularLocalRing O, ∃ nb : Fin 0 → O, (∀ i, (nb i : E) = (Fin.elim0 : Fin 0 → E) i) ∧
      CodimOne.Local.Statement.IsPartOfRegularSystem nb := by
  letI : Field O := (isField_of_coe_eq_field K hO).toField
  refine ⟨inferInstance, Fin.elim0, fun i => i.elim0, 0, Fin.elim0, ?_, ?_⟩
  · simp only [Set.range_eq_empty, Set.union_empty, Ideal.span_empty]
    ext x
    simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  · rw [ringKrullDim_eq_zero_of_field]
    simp

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem ggAt_of_coe_eq_field [Algebra.EssFiniteType k K] (F : Submodule K (Derivation k K K)) {O : Subalgebra k E}
    (hO : (O : Set E) = (K : Set E)) : IsFreeStronglyGoodAt K F O (Fin.elim0 : Fin 0 → O) := by
  letI : Field O := (isField_of_coe_eq_field K hO).toField
  have hmem : ∀ x : K, (x : E) ∈ O := fun x => by rw [← SetLike.mem_coe, hO]; exact x.2
  let f : K →ₐ[k] O :=
    { toFun := fun x => ⟨(x : E), hmem x⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      commutes' := fun _ => Subtype.ext rfl }
  have hf : Function.Surjective f := by
    intro y
    have hy : (y : E) ∈ K := by rw [← SetLike.mem_coe, ← hO]; exact y.2
    exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩
  haveI : Algebra.EssFiniteType k O := Algebra.EssFiniteType.of_surjective f hf
  haveI : Module.Finite O (Derivation k O O) :=
    Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation k O)
  have hzero : ∀ z : O, z ∈ maximalIdeal O → z = 0 := by
    intro z hz
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hz
  refine ⟨inferInstance, Module.Free.of_divisionRing _ _,
    Module.Finite.of_injective (logFoliationOn K F O (Fin.elim0 : Fin 0 → O)).subtype Subtype.val_injective, ?_⟩
  refine ⟨0, 0, Fin.elim0, Fin.elim0, fun j => j.elim0, ⟨fun j => j.elim0, fun Y hY => ⟨Fin.elim0, ?_⟩,
    fun _ _ j => j.elim0⟩, ⟨fun i => i.elim0, fun g hg => ⟨Fin.elim0, ?_⟩, fun _ _ i => i.elim0⟩,
    fun j => j.elim0, fun cv hcv => absurd (funext fun j => j.elim0) hcv⟩
  · have hY0 : Y = 0 := by
      ext z
      have h := hzero _ (hY.2 z)
      simp [h]
    simp [hY0]
  · have hg0 : g = 0 := hzero g hg.1
    simp [hg0]

end

theorem genericPointIsStronglyVeryGood : GenericPointIsStronglyVeryGood.{u} := by
  intro k E _ _ _ K F X π hS
  obtain ⟨sX, AX, -, hXc, -⟩ := hS.2.2.2.2.2.2.2.2.2.2.1
  have hpos : 0 < sX := hXc.1.1
  let A := AX ⟨0, hpos⟩
  have hfr := (hXc.1.2 ⟨0, hpos⟩).2
  have hfg : A.FG := (hXc.1.2 ⟨0, hpos⟩).1
  haveI : IsFractionRing A K := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hfr
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  haveI : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  have hOn := onor_top_coe K
  have hloc : ∀ M : Ideal (kummerNormalization K (Statement.mapToExtension K (⊤ : Subalgebra k K)) (Fin.elim0 : Fin 0 → E) 1), M.IsMaximal →
      ((localizationAt (kummerNormalization K (Statement.mapToExtension K (⊤ : Subalgebra k K)) (Fin.elim0 : Fin 0 → E) 1) M : Subalgebra k E) :
        Set E) = (K : Set E) :=
    fun M hM => localizationAt_coe_of_coe_eq_field K hOn M hM.ne_top
  refine ⟨⟨⟨one_pos, fun i => i.elim0, fun i => i.elim0, fun M hM => isRegularLocalRing_emptyBoundary_of_coe_eq_field K (hloc M hM)⟩,
    fun M hM => ⟨Fin.elim0, fun i => i.elim0, ggAt_of_coe_eq_field K F (hloc M hM)⟩⟩,
    Fin.elim0, fun i => i.elim0, fun M hM => ⟨1, one_mem _, by rw [inv_one]; exact one_mem _, by simp⟩⟩

end Foliation.AllRanks.Global.Assembly
