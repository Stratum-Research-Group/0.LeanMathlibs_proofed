import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WeightSubmoduleTermSpan
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra IntermediateField
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem trdeg_eq_one_of_transcendental_of_adjoin_eq_top {L : IntermediateField k K'} {μ : K'} (ht : Transcendental L μ)
    (hadj : IntermediateField.adjoin L (Set.range fun _ : PUnit.{u+1} => μ) = ⊤) : Algebra.trdeg L K' = 1 := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range fun _ : PUnit.{u+1} => μ)) K' := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin L (Set.range fun _ : PUnit.{u+1} => μ) := by
      rw [hadj]; trivial
    exact isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin L _))
  have hind : AlgebraicIndependent L (fun _ : PUnit.{u+1} => μ) :=
    algebraicIndependent_unique_type_iff.2 ht
  have hb : IsTranscendenceBasis L (fun _ : PUnit.{u+1} => μ) :=
    hind.isTranscendenceBasis_iff_isAlgebraic.2 halg
  rw [← hb.cardinalMk_eq_trdeg]; simp

theorem adjoin_singleton_eq_top_of_adjoin_union_eq_top {L : IntermediateField k K'} {S : Set K'} {μ : K'} (hS : S ⊆ L)
    (htop : IntermediateField.adjoin k (S ∪ {μ}) = ⊤) :
    IntermediateField.adjoin L (Set.range fun _ : PUnit.{u+1} => μ) = ⊤ := by
  set T := IntermediateField.adjoin L (Set.range fun _ : PUnit.{u+1} => μ) with hT
  have h1 : S ⊆ (T.restrictScalars k : Set K') := by
    intro z hz
    rw [IntermediateField.coe_restrictScalars]
    exact T.algebraMap_mem (⟨z, hS hz⟩ : L)
  have h2 : ({μ} : Set K') ⊆ (T.restrictScalars k : Set K') := by
    rw [Set.singleton_subset_iff, IntermediateField.coe_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ ⟨PUnit.unit, rfl⟩
  have hle : IntermediateField.adjoin k (S ∪ {μ}) ≤ T.restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset h1 h2)
  rw [htop] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top (x := x))

theorem trdeg_eq_trdeg_add_one_of_transcendental {i : K →ₐ[k] K'} {μ : K'} (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) :
    Algebra.trdeg k K' = Algebra.trdeg k K + 1 := by
  have h1 := trdeg_add_eq (A := K') k i.fieldRange
  have h2 : Algebra.trdeg k i.fieldRange = Algebra.trdeg k K :=
    (AlgEquiv.ofInjectiveField i).trdeg_eq.symm
  have h3 := trdeg_eq_one_of_transcendental_of_adjoin_eq_top ht
    (adjoin_singleton_eq_top_of_adjoin_union_eq_top (by rintro _ ⟨a, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩) htop)
  rw [← h1, h2, h3]

theorem eq_natCast_of_add_one_eq_natCast_succ {a : Cardinal.{u}} {n : ℕ} (h : a + 1 = ((n + 1 : ℕ) : Cardinal.{u})) :
    a = (n : Cardinal.{u}) := by
  have hlt : a < Cardinal.aleph0 := by
    have : a ≤ a + 1 := le_self_add
    exact lt_of_le_of_lt (this.trans h.le) Cardinal.natCast_lt_aleph0
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hlt
  have : ((m + 1 : ℕ) : Cardinal.{u}) = ((n + 1 : ℕ) : Cardinal.{u}) := by
    rw [Nat.cast_succ]; exact h
  have := Nat.cast_injective this
  simp only [Nat.add_right_cancel_iff] at this
  rw [this]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
