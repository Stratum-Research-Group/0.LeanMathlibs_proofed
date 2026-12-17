import Foliation.Curves.Local.NormalModule.DenseBlockBase
import Foliation.Statement.CodimOneInputsLocalStep

universe u

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

open Curves.Local.NormalModule

section DataSec

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem towerTopField_le_Ka_of_dfree (hS : IsStandardDenseData S) : S.towerTopField ≤ algClosureInCompletion K := S.tower.L_le_Ka hS.std.2 hS.maxThick.1 _

theorem algebraicIndependent_z_over_towerTopField (hS : IsStandardDenseData S) : AlgebraicIndependent S.towerTopField S.denseBlock := by
  let _ : Algebra S.baseWithTower S.towerTopField := (IntermediateField.inclusion S.baseWithTower_le_towerTopField).toRingHom.toAlgebra
  have : IsScalarTower S.baseWithTower S.towerTopField Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic S.baseWithTower S.towerTopField := ⟨fun y => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom S.baseWithTower S.towerTopField Ω) Subtype.val_injective]
    have h1 := (Curves.Local.Derivations.mem_relAlgClosure_iff _ _).1 (S.L_le_relAlgClosure_baseWithTower S.tower.numBlocks y.2)
    exact h1.isAlgebraic⟩
  exact AlgebraicIndependent.extendScalars (↥S.towerTopField) hS.z_indep

theorem K_le_relAlgClosureAdjoin_towerTopField_z (hS : IsStandardDenseData S) : K ≤ relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) := by
  intro x hx
  have h1 : IsAlgebraic ((IntermediateField.adjoin S.baseWithTower (Set.range S.denseBlock)).restrictScalars k) x :=
    hS.z_span x hx
  rw [IntermediateField.restrictScalars_adjoin] at h1
  have h2 : IntermediateField.adjoin k ((S.baseWithTower : Set Ω) ∪ Set.range S.denseBlock) ≤
      IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | hw)
    · exact IntermediateField.subset_adjoin k _ (Or.inl (S.baseWithTower_le_towerTopField hw))
    · exact IntermediateField.subset_adjoin k _ (Or.inr hw)
  exact (Curves.Local.Derivations.mem_relAlgClosure_iff _ _).2 (isAlgebraic_of_intermediateField_le h2 h1).isIntegral

theorem isInfiniteBreadthBlock_of_dfree (hS : IsStandardDenseData S) (hc2 : 0 < S.trdeg) : S.IsInfiniteBreadthBlock := by
  have htop : ∀ l, breadth S.towerTopField (S.denseBlock l) = ⊤ := fun l => hS.maxThick.2.2 _ (hS.z_mem l)
  refine ⟨⟨hc2, fun t => field_le_Ka (hS.z_mem t), algebraicIndependent_z_over_towerTopField S hS, fun t => ?_⟩, htop, ?_⟩
  · rw [htop t]
    exact (eq_top_iff.2 ((htop t).symm.le.trans (Curves.Local.NormalModule.br_mono_field (le_relAlgClosureAdjoin _ _) _))).symm
  · show S.towerSnocDense.stageField F S.towerSnocDense.numBlocks = algClosureInCompletion K
    rw [S.tower.L_snoc_J S.denseBlock F]
    refine le_antisymm ?_ ?_
    · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset (fun x hx => towerTopField_le_Ka_of_dfree S hS hx) ?_
      rintro _ ⟨l, rfl⟩; exact Curves.Local.NormalModule.le_relAlgClosure _ (hS.z_mem l)
    · have := relAlgClosure_le_relAlgClosure_of_le_relAlgClosure (K_le_relAlgClosureAdjoin_towerTopField_z S hS)
      exact this

end DataSec

section DataSec

variable {F : MonomialFrame K} (S : DenseBlockData F)

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.Curves.Local.Derivations.TowerChart

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

end Foliation.Curves.Local.Derivations.TowerChart

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section DataSec

variable {F : MonomialFrame K} (S : DenseBlockData F)

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section DataSec

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem towerTopField_eq_Ka_of_no_block (hS : IsStandardDenseData S) (hc2 : S.trdeg = 0) : S.towerTopField = algClosureInCompletion K := by
  refine le_antisymm (towerTopField_le_Ka_of_dfree S hS) ?_
  have h1 : IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) ≤ S.towerTopField := by
    rw [IntermediateField.adjoin_le_iff]
    refine Set.union_subset (fun x hx => hx) ?_
    rintro _ ⟨l, rfl⟩
    exact absurd l.2 (by omega)
  have h2 : K ≤ relAlgClosure S.towerTopField := (K_le_relAlgClosureAdjoin_towerTopField_z S hS).trans (Curves.Local.NormalModule.relAlgClosure_mono h1)
  have h3 := relAlgClosure_le_relAlgClosure_of_le_relAlgClosure h2
  rwa [relAlgClosure_L_eq_self] at h3

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition
