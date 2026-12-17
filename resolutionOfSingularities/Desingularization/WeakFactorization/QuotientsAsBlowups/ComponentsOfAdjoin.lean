import Desingularization.WeakFactorization.QuotientsAsBlowups.BlowupChartPredicates
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {ι : Type*} [AddMonoid ι] [DecidableEq ι]

theorem mem_component_of_mem_iSup (pc : ι → Submodule k L) (hind : iSupIndep pc) (N : ι → Submodule k L)
    (hN : ∀ l, N l ≤ pc l) (x : L) (hx : x ∈ ⨆ l, N l) (m : ι) (hm : x ∈ pc m) : x ∈ N m := by
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp N x).1 hx
  have hfm : f m ∈ pc m := hN m (hf m)
  have key : (f.sum fun _ y => y) = f m + (f.erase m).sum (fun _ y => y) := by
    conv_lhs => rw [← Finsupp.single_add_erase m f]
    rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl]
  have hrest : (f.erase m).sum (fun _ y => y) ∈ ⨆ (j : ι) (_ : j ≠ m), pc j := by
    refine Submodule.sum_mem _ (fun i hi => ?_)
    have hne : i ≠ m := (Finset.mem_erase.1 (by rwa [Finsupp.support_erase] at hi)).1
    rw [Finsupp.erase_ne hne]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hne (hN i (hf i)))
  have hmem : (f.erase m).sum (fun _ y => y) ∈ pc m := by
    have : (f.erase m).sum (fun _ y => y) = (f.sum fun _ y => y) - f m := by
      rw [key, add_sub_cancel_left]
    rw [this]
    exact sub_mem hm hfm
  have h0 := Submodule.disjoint_def.1 (hind m) _ hmem hrest
  rw [key, h0, add_zero]
  exact hf m

theorem mul_mem_iSup_span (P : ι → Set L) (hmul : ∀ l l' x y, x ∈ P l → y ∈ P l' → x * y ∈ P (l + l'))
    (x y : L) (hx : x ∈ ⨆ l, Submodule.span k (P l)) (hy : y ∈ ⨆ l, Submodule.span k (P l)) :
    x * y ∈ ⨆ l, Submodule.span k (P l) := by
  rw [Submodule.iSup_span] at hx hy ⊢
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨l, ha⟩ := Set.mem_iUnion.1 ha
  obtain ⟨l', hb⟩ := Set.mem_iUnion.1 hb
  exact Set.mem_iUnion.2 ⟨l + l', hmul l l' a b ha hb⟩

theorem mem_iSup_span_of_mem_adjoin (P : ι → Set L) (h1 : (1 : L) ∈ P 0)
    (hmul : ∀ l l' x y, x ∈ P l → y ∈ P l' → x * y ∈ P (l + l')) (S : Set L)
    (hS : ∀ x ∈ S, x ∈ ⨆ l, Submodule.span k (P l)) :
    ∀ c ∈ Algebra.adjoin k S, c ∈ ⨆ l, Submodule.span k (P l) := by
  intro c hc
  let A : Subalgebra k L := (⨆ l, Submodule.span k (P l)).toSubalgebra
    (Submodule.mem_iSup_of_mem 0 (Submodule.subset_span h1))
    (fun x y hx hy => mul_mem_iSup_span P hmul x y hx hy)
  have hle : Algebra.adjoin k S ≤ A := Algebra.adjoin_le (fun x hx => hS x hx)
  exact hle hc

theorem mem_span_component_of_mem_adjoin (pc : ι → Submodule k L) (hind : iSupIndep pc) (P : ι → Set L) (hP : ∀ l, P l ⊆ pc l)
    (h1 : (1 : L) ∈ P 0) (hmul : ∀ l l' x y, x ∈ P l → y ∈ P l' → x * y ∈ P (l + l')) (S : Set L)
    (hS : ∀ x ∈ S, x ∈ ⨆ l, Submodule.span k (P l)) (c : L) (hc : c ∈ Algebra.adjoin k S) (m : ι)
    (hm : c ∈ pc m) : c ∈ Submodule.span k (P m) := by
  exact mem_component_of_mem_iSup pc hind (fun l => Submodule.span k (P l))
    (fun l => Submodule.span_le.2 (hP l)) c
    (mem_iSup_span_of_mem_adjoin P h1 hmul S hS c hc) m hm

end

end Desingularization.WeakFactorization.QuotientsAsBlowups
